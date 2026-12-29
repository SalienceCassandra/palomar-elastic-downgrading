# Finite audit of the budget obstruction width

Run `python3 -B width.py` in this directory and compare standard output to `results.json`. Only Python's standard library is used. The tests run without network access, random samples or imported proof code.

Each demand is a vector of nonnegative integer lower bounds on a single output vector. The output has integer coordinates and must meet a weighted sum budget B. Both the weights and B are nonnegative integers. A minimal obstruction is a family that admits no output but becomes feasible after any one row is deleted. The width is the largest size of such a family, with default zero. Every infeasible finite family contains a minimal obstruction by deletion.

The proposed width k is the largest size of a nonempty set of positive-weight **coordinates** whose total weight after omitting a cheapest member is at most B. If there is no positive coordinate, the width is zero. When the budget itself is an optional row, the prediction is k + 1 if k is positive, and zero otherwise. Without a budget row any finite family of lower bounds is feasible.

## Two calculations

1. The direct check explicitly lists all demand vectors and all candidate output vectors with entries from 0 through B + 1. It forms the set of outputs satisfying each row, intersects these sets for every possible row subset, and tests each single deletion. It handles the fixed-budget and selectable-budget interpretations separately. This calculation does not use the componentwise maximum test. For the finite input box, clipping any output to that same box preserves all satisfied lower bounds and cannot increase cost.
2. A second check searches for minimal obstructions by computing componentwise maxima in weighted coordinates. Rows with identical weighted vectors can share one representative, because coordinates of zero weight are unrestricted. A row already covered by the join of the other rows (their componentwise maximum) is redundant in every larger family. Once a family fails, no strict superset can be minimal. These two pruning rules leave every minimal obstruction in the reduced family. No candidate width is used to stop the search. Each largest witness is rechecked on its original scale.

To cover larger demand coordinates at a fixed parameter tuple, note that a demand above B + 1 at a positive rate already fails by itself. Replacing it by B + 1 preserves that failure. Coordinates at zero weight do not constrain budget feasibility. Repeated identical demands cannot both occur in a minimal obstruction.

## Scope and outcome

| Calculation | Tested inputs | Result |
|---|---|---|
| Direct output enumeration | All ordered weights 0–3 in dimensions 0–2 for B = 0–2, and dimension 3 at B = 0 | 127 parameter choices |
| Fixed budget | All demand subsets for the direct grid | 1,073,526 families, 711 minimal obstructions |
| Budget as one extra selectable row | All demand and budget subsets for the direct grid | 2,147,052 families, 711 minimal obstructions |
| Pruned search | Nondecreasing weights 0–4 in dimensions 0–4 for B = 0–3 and dimension 5 for B = 0–2, plus six specified cases | 888 parameter choices, 214,603 minimal obstructions after weighting and removing repeated rows |

The grids overlap. In the pruned search the numbers of parameter choices at widths 0 through 5 were 23, 596, 231, 33, 4 and 1. The direct calculation compared both conventions to their predicted widths and cross-checked the pruned calculation. When every weight is positive, the two calculations also agreed on the entire histogram of minimal core sizes. All 12 altered rules had explicit counterexamples.

## Examples that distinguish the rules

- At weights (1, 3) and B = 1, the width is one. Ignoring the larger weight instead of the smaller would predict two.
- At (2, 2, 2) and B = 4, the three unit-coordinate demands just fit in pairs and fail together. The three equal weights correspond to three distinct coordinates.
- At (1, 1) and B = 2, Boolean demands never exceed budget. The integer demands (2, 0) and (0, 1) fail together but fit separately. Restricting to Boolean demands would miss this obstruction.
- At dimension zero or with all weights zero, no finite obstruction exists, even if the budget is a selectable row. At (1, 1) and B = 1 the two unit demands give fixed width two and selectable-budget width three.

These are independent tests of the interpretation and small instances. The universal result requires a mathematical proof.

## General downward-closed policies

Run `python3 -B policies.py` and compare the output to policies.log. This tests the general theorems by intersections of sets of admissible output vectors. It enumerates all downward-closed predicates on grids of (dimension, largest coordinate) equal to (0,1), (1,3), (2,1), (2,2) and (3,1). A grid predicate is extended to arbitrary natural vectors by truncating each coordinate at the grid maximum. A finite set of demands can be clipped at that maximum and any feasible grid answer lifted by taking its maximum with the original demands.

The program merges equal constraints and drops always-true ones. Neither can increase the size of an inclusion-minimal infeasible family. It tests 53 fixed policies and 330 policy classes. Classes are exhaustive on grids with at most four points. On the other grids every singleton is checked, along with every pair on the three-dimensional Boolean cube. The two test conventions handle an everywhere-false rule differently. A fixed false rule fails already without demands. A false rule attached to a row first fails on that row. The zero-width case for all-unrestricted policies is checked separately.
