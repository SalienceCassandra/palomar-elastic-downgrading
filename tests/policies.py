"""Direct finite-grid checks of arbitrary downsets and the row-dependent shift.
Products of full finite chains are used. They lift to the unbounded model
by clipping coordinates at the top row. Output and feasibility are explicit.
"""
from itertools import product,combinations
from collections import Counter

def subs(n):
    for s in range(1<<n):
        yield [i for i in range(n) if s>>i&1]
def all_maxwidth(full,rows):
    # Compute intersections of all different sets of permissible outputs.
    # Exclude the empty subfamily when finding the largest minimal conflict.
    sets=sorted(set(rows)-{full})
    live=[full]
    largest=0
    for m in range(1,1<<len(sets)):
        bit=m & -m
        hit=live[m^bit] & sets[bit.bit_length()-1]
        live.append(hit)
        if not hit and all(live[m^(1<<i)] for i in range(len(sets)) if m>>i&1):
            largest=max(largest,m.bit_count())
    return largest,len(live)
def run():
    cnt=Counter()
    for d,top in [(0,1),(1,3),(2,1),(2,2),(3,1)]:
        X=list(product(range(top+1),repeat=d))
        full=(1<<len(X))-1
        le=lambda x,y:all(a<=b for a,b in zip(x,y))
        ls=[sum(1<<i for i,x in enumerate(X) if le(x,y)) for y in X]
        us=[sum(1<<i for i,y in enumerate(X) if le(x,y)) for x in X]
        ideals=[m for m in range(full+1) if all(not m>>i&1 or m&l==l for i,l in enumerate(ls))]
        width={}
        for p in ideals:
            w=max((sum(a>0 for a in X[i]) for i,l in enumerate(ls)
                   if (l & ~p)==(1<<i)),default=0)
            width[p]=w
            # An identically false policy is already impossible on the empty demand set.
            measured,n=all_maxwidth(p,[p & u for u in us])
            if p==0:assert measured==0
            assert measured==w
            cnt['fixed_policies']+=1
            cnt['fixed_intersections']+=n
        # Exhaust all policy families on up to four points, all individual
        # policies on the larger grids, plus pairs for the 3-dimensional cube.
        if len(X)<=4:families=([ideals[i] for i in s] for s in subs(len(ideals)))
        elif d==3:families=[(i,) for i in ideals]+list(combinations(ideals,2))
        else:families=[(i,) for i in ideals]
        for A in families:
            expect=1+max(width[p] for p in A) if any(p!=full for p in A) else 0
            measured,n=all_maxwidth(full,us+[p&u for p in A for u in us])
            assert measured==expect,(d,top,A,measured,expect)
            cnt['mixed_policy_classes']+=1
            cnt['mixed_intersections']+=n
            cnt['mixed_zero_cases']+=expect==0
    for key in sorted(cnt):print(key,cnt[key])
    print('PASS. Every finite-grid rule was checked by intersections of admissible output sets.')
if __name__=='__main__':run()
