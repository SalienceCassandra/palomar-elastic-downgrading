# What the result adds

**Assessment for review, 29 December 2026.** The clearest contribution to evaluate is the classification of all possible supports of minimal integer budget violations, the resulting sharp cutoff at every budget, and the exact cost in rows of making a restriction selectable. The project adapts an existing local condition. Historical priority remains open.

## The link to downgrading

In the earlier Elastic Downgrading work, one stored label can cover several inputs if a decoder can give answers that work for every input with that label. Each query has its own answer. For one label, collect all those answers into one vector. Each original input becomes a row of demands on the vector.

A tolerance interval supplies a lower bound and an upper bound. A separately affordable response supplies another upper bound. All the upper bounds of one row form a downward-closed box. If the shared maximum leaves that box, a single coordinate shows why. Keep the row supplying that coordinate and the row supplying the failed upper bound. They may be the same row. This recovers the old pair test.

A common spending limit changes the geometry. The separate maxima may each be affordable, yet together exceed the limit. With unit prices and a budget of d − 1 in d positive dimensions, the d separate unit demands all become essential. If the budget belongs to an optional row, adding a zero-demand row carrying that restriction makes d + 1 rows essential. This distinction persists even when d is very large. It gives an exact reason why pairwise compression of the evidence can lose a failure.

The certificate here preserves a **reason for infeasibility**. It need not preserve every answer, the least feasible vector of a different instance, or the optimum number of labels. The question concerns a single proposed group of inputs. Deciding how to partition many inputs into such groups is a separate problem.

## Comparison at theorem level

### 1. The fixed policy has an established order-theoretic interpretation

[Adam Přenosil, *Filter classes of upsets of distributive lattices*, §2.1, pp. 3–4](https://arxiv.org/abs/2111.09806v2) introduces the finite meet test for n-filters and discusses the dual n-ideal condition. Reverse the order and use coordinatewise maximum as join. For positive k, singleton tests place the demands inside the accepted set. Feasibility of every small group then says all its small joins are accepted. The implication to acceptance of the full join is exactly the n-ideal condition in this setting. Duplicates do not matter.

The fixed-policy contribution is to **compute the least order on a finite product of natural chains** by supports of minimal excluded vectors. The presentation also handles k = 0 explicitly. A policy rejecting everything rejects the empty family, so the fixed implication holds vacuously. If the same restriction must be supplied by a row, the empty family is feasible.

### 2. The obstruction size is a Helly-type quantity

[A. Basu, T. Chen, M. Conforti and H. Jiang, *Helly systems and certificates in optimization*, §3](https://arxiv.org/abs/2111.05225) relate Helly numbers to critical families. For a fixed policy take the universe of accepted vectors. Each row selects the vectors above its lower bound. In the row-dependent version take the entire product as universe, and intersect each row's upper set with its own allowed policy. A failure is an empty intersection. A minimal failure has nonempty intersection after any row is removed.

This identifies the general organizing principle. Our questions fix precisely which row sets are allowed. The extra row in the sharp lower bound carries only a policy. All the demand rows can be unrestricted. If policy and demand are intrinsically coupled, this construction might be unavailable. A purported universal extra row would be wrong for a model in which the same nontrivial budget applies to every nonempty subfamily.

### 3. Minimal integer violations occur in earlier enumeration work

[L. Khachiyan, E. Boros, K. Elbassioni, V. Gurvich and K. Makino, METR 2007-24, §2, equation (3) and Theorem 3](https://www.keisu.t.u-tokyo.ac.jp/data/2007/METR07-24.pdf) study generating extremal points under monotone constraints on finite integer boxes. A weighted sum belongs to that setting. Even here a positive-price coordinate i of a minimal violation cannot exceed floor(B / wᵢ) + 1, since decreasing it by one must restore feasibility. Free coordinates are zero. Thus unbounded input multiplicities alone do not separate this question from finite boxes.

The difference lies in the output. We ask whether a **specified support** occurs at all and how large such a support can be. We can answer both without enumerating the minimal vectors. Sort once for the threshold as a function of B.

### 4. Deleting an item and decreasing it by one are distinct

[A. Atamtürk, *Cover and Pack Inequalities for (Mixed) Integer Programming*, §5](https://atamturk.ieor.berkeley.edu/pubs/_published/aor139-2005.pdf) studies integer knapsack covers. At fixed positive quantities, deleting an entire coordinate can restore feasibility even though decreasing it by one does not. With weights (1, 1), budget 2 and vector (2, 2), removing either coordinate works. Reducing it by one leaves cost 3.

Our proof [relates the two tests](Minimal.lean) at the level of attainable supports. Descend below a deletion-minimal failure until no one-unit decrement is possible while keeping failure. No coordinate in the original support can disappear, since then the new failure would lie below an accepted deletion. For the example, (2, 1) works. This proves existence of a possibly different vector with precisely the same support.

For a proposed positive support choose its cheapest index j. Let R be the sum of the other unit prices. Necessity follows by deleting j. For sufficiency take one unit of each other resource and 1 + floor((B − R) / wⱼ) of j. The overshoot is between 1 and wⱼ inclusive, so any one-unit decrease restores feasibility. The first k + 1 positive prices minimize R among supports of that size. Equality R = B already gives failure of the k-row rule. This is where the strict inequality comes from.

## Why narrow the earlier project?

The earlier collection combines several classical devices. This table records the strongest parallels found. It does not claim that a cited author states the entire earlier development.

| Earlier component | Closest comparison and scope |
| --- | --- |
| Exact labels for answer profiles | [H. Klauck, Fact 2.7](https://arxiv.org/pdf/cs/0111062) counts distinct rows in deterministic one-way Boolean communication. A label identifies a row. Converting alphabet size to fixed-length bits introduces a ceiling of a logarithm for nonempty alphabets. |
| Repair labels given an existing label | [G. N. Nair, equation (10)](https://arxiv.org/pdf/1112.3471) uses a worst-case conditional range on a log scale. At the alphabet level this corresponds to the largest remaining profile count inside one cell. |
| Scalar minimax error with price caps | [N. Krivulin, Corollary 4](https://arxiv.org/pdf/1810.10255) treats the continuous constrained Chebyshev problem. In one dimension with a common affordable ceiling, the integer threshold combines the rounded half-range with the nonnegative excess of the largest target over the ceiling. The earlier account handles integer rates and base-charge feasibility explicitly. |
| Fewest scalar labels | The interval piercing theorem attributed to Gallai, recalled in [S. Zerbib, Oberwolfach Report 19/2017, p. 1194](https://publications.mfo.de/bitstream/handle/mfo/3583/OWR_2017_19.pdf?isAllowed=y&sequence=1#page=60), applies after forming the permitted intervals. |
| Joint labels for many queries | [Chandran, Francis and Sivadasan, Theorem 1](https://arxiv.org/pdf/cs/0607092) discuss the graph representation through intersections of unit interval graphs, relevant to equal tolerances. [S. Basu, Seo and Varshney, Definitions 1–3](https://arxiv.org/pdf/2204.02586) use hypergraphs for function computation under maximal distortion, with a coding-rate objective. Neither comparison equates an asymptotic rate with the finite label count. |
| Propagation of approximation error and costs | [Kellison and Hsu, *Numerical Fuzz*](https://arxiv.org/pdf/2405.04612) compose sensitivity-scaled error bounds. [Mathlib's discrete Gronwall results](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/ODE/DiscreteGronwall.html#discrete_gronwall_prod_general) give related product-and-sum bounds for recurrences. Exact arithmetic counts in the earlier project depend on its stated cost model. |

## Limits of the search

The comparison covered n-ideals and finite joins, Helly certificates, monotone integer inequalities, knapsack covers and nearby formulations using multi-level games and monomial supports. The cited passages establish the comparisons above. I did not locate the complete support and price formula in those sources. Related results may use different terminology, be implicit corollaries, or exist in literature or formal libraries outside this search. No independent expert has determined novelty.

The five compared declarations are in [Solution.lean](Solution.lean). The explanatory translations to coding, Helly systems and the earlier research program are mathematical commentary. No external source is assumed as a Lean axiom.
