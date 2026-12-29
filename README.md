# Sharp local tests for shared integer answers under a budget

How many requests do we have to keep to explain why no single answer works? Each request is a list of minimum quantities. A shared answer must satisfy them all. A failed budget test can always be demonstrated by a small subset of requests. This project computes the smallest universal bound on its size.

Read the [five-page paper](Elastic-Budget-Tests.pdf), [comparison with earlier work](PRIOR_ART.md) and [exact statements](Challenge.lean). The [proofs](Solution.lean) use Lean 4.37.1 and Mathlib. This is the substantive formalization. It builds independently of the earlier Elastic Downgrading project.

## A usable rule

Sort the positive integer unit prices, retaining duplicates. If there are none, the answer is zero. Otherwise start at width one, skip the first price and form cumulative sums of the others. Add one to the width at each sum less than or equal to the integer budget.

For prices 2, 3, 5, 9 the breakpoints are 3, 8, 17. At budget 7, checking all groups of at most two requests always suffices. At 8, take three requests for one unit of resource 1, 2 and 3 respectively. Pair costs are 5, 7 and 8. All three together cost 10. Every pair passes, but three requests can be necessary to demonstrate failure.

The prices, budget and quantities are nonnegative integers. Quantities can be arbitrarily large. The rule measures the largest necessary certificate across all finite families for fixed prices and budget. To evaluate a particular family, take its coordinatewise maximum and price it once. There is no need to enumerate subsets. No claim about time saved on every input follows from the size bound.

## Five statements

A policy is downward closed when it accepts every vector below an accepted one in the coordinatewise order. A vector is minimally rejected when it fails but every strictly smaller vector passes. The support of a vector is the set of its positive coordinates. Subfamilies may use different answers. Tests include the empty family.

| Lean declaration | Meaning |
| --- | --- |
| `Elastic.fixed_tests` | For finite coordinate sets, testing up to k rows works for one fixed policy exactly when each minimally rejected vector has support size at most k. The maximum defaults to zero. A fixed policy that rejects everything already fails the empty test. |
| `Elastic.row_tests` | Each row may add its own policy from a class or be unrestricted. Testing up to k + 1 rows works exactly when every policy in that class has fixed width at most k. In the lower bound, a separate row carries the offending policy. |
| `Elastic.zero_tests` | Zero-row tests in the row-dependent model suffice exactly when every allowed policy accepts everything. This includes the empty class. Otherwise the width is one plus the maximum fixed width. This boundary theorem does not require the coordinates to be finite. |
| `Elastic.minimal_budget_supports` | A set occurs as the support of a minimally over-budget vector exactly when it is nonempty, its prices are positive and the sum of its unit prices after deleting a cheapest one is at most the budget. |
| `Elastic.uniform_budget_tests` | If at most k prices are positive, k rows suffice for every budget. Otherwise one choice of the k + 1 lightest positive coordinates works for all budgets. Testing k rows suffices exactly when the budget is strictly below their sum after one cheapest price is deleted. |

The price theorems require a finite coordinate type with decidable equality. Equal prices on distinct coordinates count separately. A free coordinate can never be needed in a minimal violation. The extra-row result depends on the freedom to include unrestricted rows. It need not describe models in which all rows carry the same mandatory restriction.

## Reproduce the checks

Use a clean directory at the project root with the pinned Lean toolchain available through elan. The initial package fetch needs network access or a populated compatible cache. Run the checks below in Bash with Python 3.11 or later and GNU coreutils. The finite tests use only the Python standard library.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
python3 -B audit/verify_pair.py .
lake exe cache get
lake build Challenge Solution
lake env lean Solution.lean
lake env lean --stdin < audit/queries.txt | diff -u audit/axioms.txt -
python3 -B tests/width.py | diff -u tests/results.json -
python3 -B tests/policies.py | diff -u tests/policies.log -
```

[Challenge.lean](Challenge.lean) contains five intentional statement placeholders. Building it produces expected warnings. It imports only Mathlib. [Solution.lean](Solution.lean) proves the five statements using separate modules and never imports the challenge. [Width.lean](Width.lean), [Anchored.lean](Anchored.lean) and [Boundary.lean](Boundary.lean) handle the policy models. [Prices.lean](Prices.lean) builds a sharp witness and [Minimal.lean](Minimal.lean) relates the deletion and minimal-vector formulations. [SortedPrices.lean](SortedPrices.lean) and [PrefixExists.lean](PrefixExists.lean) establish the prefix rule and the required choice of indices.

## What was checked

- The [Lake build](audit/lake-build.log) used cached dependencies. The [axiom report](audit/axioms.txt) covers 25 supporting theorems and five main results. Only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound` occur.
- The local [Comparator record](audit/verification.json) includes the effective configuration, tool digests and reports from Lean, NanoDa and Con-Ron in verified mode. All three succeeded. Con-Ron reported reordering two declarations for natural multiplication and accepted 5,933 declarations. Build, dependency resolution and export were separate from comparison and appear as skipped within Comparator. This run used trusted local exports without Bubblewrap. The submitted [configuration](comparator.json) leaves external kernel selection to the verifier.
- [Source digests](audit/inputs.json) tie the comparison to the source files. The check script validates those files and recorded outcomes. It does not replay the kernels or authenticate a signer. Compiled objects and exports are omitted. [Synthetic controls](audit/comparator-controls.json) show how the checker handled a changed type, a proof hole and a new axiom in a toy example.
- The [test notes](tests/README.md) explain the independent finite calculations, the pruning rules, the test limits and the negative controls. The [intake checks](audit/metadata.txt) cover the local metadata parser snapshot and seven invalid inputs. No hosted verification, license detection, editorial acceptance or priority determination is implied.

## Attribution and review

Cassandra Gustafson directed the research program and requested the formalization and stress tests. AI assistance included proposing this precise extension, developing proofs, writing Lean and Python, reviewing related work and drafting the text. The [metadata](formalization.yaml) records the adaptation of an established local condition, the additional results and the current unchecked human review status.

Cassandra Gustafson is the responsible author and maintainer. This project is released under [Apache-2.0](LICENSE). The [Palomar workflow](.github/workflows/palomar.yml) runs a full mechanical preflight against the pushed commit. Its outcome is distinct from Palomar editorial review and registration.
