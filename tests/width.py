"""Independent finite checks of the integer lower-demand budget theorem.
Run python3 -B width.py. No third-party libraries. The report is deterministic.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json


def require(p, detail):
    if not p:
        raise ValueError(detail)


def powerset(xs):
    for k in range(len(xs) + 1):
        yield from combinations(xs, k)


def predicted(w, budget):
    """Enumerate subsets of coordinates, preserving repeated weights."""
    pos = [a for a in w if a > 0]
    return max((len(s) for s in powerset(pos)
                if s and sum(s) - min(s) <= budget), default=0)


def charge(w, z):
    return sum(a * b for a, b in zip(w, z))


def explicit_models(w, budget, ceiling=None):
    """All demands, all outputs, and every subset, including a selectable budget row.
    Model sets are bitmaps of candidate outputs. No join formula or pruning is used.
    """
    if ceiling is None:
        ceiling = budget + 1
    box = list(product(range(ceiling + 1), repeat=len(w)))
    tests = []
    for v in box:
        tests.append(sum(1 << j for j, z in enumerate(box)
                         if all(x <= y for x, y in zip(v, z))))
    budget_models = sum(1 << j for j, z in enumerate(box)
                        if charge(w, z) <= budget)
    boundary = 1 << len(box)
    tests.append(budget_models)
    models = [0] * (2 * boundary)
    models[0] = (1 << len(box)) - 1
    fixed = Counter()
    separate = Counter()
    for mask in range(1, len(models)):
        first = mask & -mask
        answers = models[mask ^ first] & tests[first.bit_length() - 1]
        models[mask] = answers
        if not answers and minimal(models, mask, models[0]):
            separate[mask.bit_count()] += 1
        if mask < boundary and not (answers & budget_models):
            if minimal(models, mask, budget_models):
                fixed[mask.bit_count()] += 1
    return fixed, separate, boundary


def minimal(models, subset, allowed):
    rest = subset
    while rest:
        bit = rest & -rest
        if not (models[subset ^ bit] & allowed):
            return False
        rest ^= bit
    return True


def join(xs, d):
    out = [0] * d
    for z in xs:
        for j, v in enumerate(z):
            out[j] = max(out[j], v)
    return tuple(out)


def costed_cores(w, budget, ceiling=None):
    """Search minimal infeasible demand families without using the candidate formula.
    Work in weighted coordinates and keep one copy of each equal weighted vector.
    A row equal to zero, or covered by the join of its peers, is redundant forever.
    Every strict superset of an infeasible family is nonminimal.
    """
    d = len(w)
    if ceiling is None:
        ceiling = budget + 1
    levels = [sorted({a * i for i in range(ceiling + 1)}) for a in w]
    empty = (0,) * d
    counts = Counter()
    stats = Counter()
    witness = {}
    light = []
    for z in product(*levels):
        stats['weighted_rows'] += 1
        if sum(z) > budget:
            counts[1] += 1
            witness.setdefault(1, (z,))
        elif z != empty:
            light.append(z)

    def extend(prefix, old, start):
        for j in range(start, len(light)):
            z = light[j]
            stats['prefix_trials'] += 1
            now = tuple(map(max, old, z))
            if now == old:
                continue
            family = prefix + (z,)
            # Descendants cannot restore a redundant row.
            if any(join(family[:k] + family[k+1:], d) == now
                   for k in range(len(prefix))):
                continue
            if sum(now) <= budget:
                extend(family, now, j + 1)
                continue
            if all(sum(join(family[:k] + family[k+1:], d)) <= budget
                   for k in range(len(family))):
                counts[len(family)] += 1
                witness.setdefault(len(family), family)
    extend((), empty, 0)
    k = max(counts, default=0)
    original = [[u // a if a else 0 for u, a in zip(row, w)]
                for row in witness.get(k, ())]
    if k:
        require(charge(w, join(original, d)) > budget, ('feasible witness', w, budget))
        for i in range(k):
            sub = original[:i] + original[i+1:]
            require(charge(w, join(sub, d)) <= budget, ('nonminimal', w, budget, i))
    return counts, stats, original


def exhaustive_small():
    totals = Counter()
    for d in range(4):
        # All ordered patterns, not only one representative of each permutation.
        for b in range(1 if d == 3 else 3):
            for w in product(range(4), repeat=d):
                cf, cs, families = explicit_models(w, b)
                ck, _, _ = costed_cores(w, b)
                f = max(cf, default=0)
                s = max(cs, default=0)
                require(f == predicted(w, b) == max(ck, default=0),
                        ('fixed budget', w, b, f, ck))
                require(s == (f+1 if f else 0), ('separate budget', w, b, f, s))
                # Multisets of positive weights remain distinct coordinates.
                if all(w):
                    require(cf == ck, ('core size histogram', w, b, cf, ck))
                totals.update(patterns=1, fixed_families=families,
                              standalone_families=2*families,
                              fixed_minimal_cores=sum(cf.values()),
                              standalone_minimal_cores=sum(cs.values()))
    return totals


def larger_grid():
    totals = Counter()
    widths = Counter()
    # Up to permutation, 0..4 per weight. Extra all-unit, tied and sparse cases.
    cases = [(w,b) for d in range(6) for b in range(4 if d <= 4 else 3)
             for w in combinations_with_replacement(range(5),d)]
    cases.extend([((1,1,1,1),4), ((1,1,1,1,1),4), ((2,2,2,2),6),
                  ((0,1,2,2,4),8), ((0,0,3,3,8),11), ((1,2,4,8),12)])
    for w,b in cases:
        ck, stats, _ = costed_cores(w,b)
        k = max(ck, default=0)
        require(k == predicted(w,b), ('subset formula', w,b,k))
        widths[k] += 1
        totals.update(stats)
        totals.update(patterns=1, raw_rows=(b+2)**len(w),
                      weighted_minimal_cores=sum(ck.values()))
    return {'counts': totals, 'width_histogram': widths}


def controls():
    checks = []
    def case(label, w, b, wrong, optional=False):
        _, _, rows = costed_cores(w,b)
        actual = len(rows) + int(bool(rows) and optional)
        require(actual != wrong, ('mutation survived', label, w, b, wrong))
        checks.append(dict(label=label, weights=w, budget=b, standalone=optional,
                           correct=actual, mutation=wrong, demand_witness=rows))
    def wrong_formula(w, b, f):
        return max((len(s) for s in powerset(w) if s and f(s,b)), default=0)
    case('omit most expensive', (1,3), 1,
         wrong_formula((1,3),1,lambda s,b:sum(s)-max(s)<=b))
    case('strict inequality at equality', (2,2,2), 4,
         wrong_formula((2,2,2),4,lambda s,b:sum(s)-min(s)<b))
    case('omit no weight', (1,1), 1,
         wrong_formula((1,1),1,lambda s,b:sum(s)<=b))
    case('treat equal weights as one coordinate', (2,2,2), 4,
         predicted((2,),4))
    case('count zero weights as active', (0,0,1), 1,
         wrong_formula((0,0,1),1,lambda s,b:sum(s)-min(s)<=b))
    case('ignore relative sizes', (0,1,2,100), 3,
         predicted((1,1,1),3))
    case('allow Boolean demands only', (1,1), 2,
         max(costed_cores((1,1),2,ceiling=1)[0],default=0))
    case('truncate demands at B instead of B+1', (1,), 2,
         max(costed_cores((1,),2,ceiling=2)[0],default=0))
    case('ignore singleton for B=0', (0,3), 0, 0)
    case('always add a standalone row', (), 1, 1, True)
    case('always add a row with zero rates', (0,0), 0, 1, True)
    case('never add a standalone row', (1,1), 1, predicted((1,1),1), True)
    return checks


if __name__ == '__main__':
    report = {'direct': exhaustive_small(), 'pruned': larger_grid(),
              'mutations': controls()}
    print(json.dumps(report, sort_keys=True, indent=2))
