module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Minimal
public import PrefixExists

public section
namespace Elastic
open Finset

/-- One shared downward-closed policy. A test on at most k rows suffices
uniformly precisely when each minimal rejected vector uses at most k coordinates. -/
theorem fixed_tests {I : Type} [Fintype I] (P : (I → ℕ) → Prop) (k : ℕ)
    (down : ∀ z y : I → ℕ, (∀ i, z i ≤ y i) → P y → P z) :
    (∀ (X : Type) (q : X → I → ℕ) (s : Finset X),
      (∀ t ⊆ s, t.card ≤ k →
        ∃ z : I → ℕ, P z ∧ ∀ x ∈ t, ∀ i, q x i ≤ z i) →
      ∃ z : I → ℕ, P z ∧ ∀ x ∈ s, ∀ i, q x i ≤ z i) ↔
      ∀ z : I → ℕ, (¬ P z ∧ ∀ u : I → ℕ, (∀ i, u i ≤ z i) → u ≠ z → P u) →
          (univ.filter (fun i => 0 < z i)).card ≤ k :=
  by
    classical
    exact Recovery.min_criterion P k down

/-- Each row can impose a separate allowed policy or be unrestricted.
The extra row permits the policy itself to be part of the obstruction. -/
theorem row_tests {I : Type} [Fintype I] (k : ℕ)
    (A : ((I → ℕ) → Prop) → Prop)
    (down : ∀ P, A P → ∀ z y : I → ℕ, (∀ i, z i ≤ y i) → P y → P z) :
    (∀ (X : Type) (q : X → I → ℕ) (p : X → (I → ℕ) → Prop) (s : Finset X),
      (∀ x ∈ s, A (p x) ∨ (∀ z, p x z)) →
      (∀ t ⊆ s, t.card ≤ k+1 →
        ∃ z : I → ℕ, ∀ x ∈ t, p x z ∧ ∀ i, q x i ≤ z i) →
      ∃ z : I → ℕ, ∀ x ∈ s, p x z ∧ ∀ i, q x i ≤ z i) ↔
      ∀ P, A P → ∀ z : I → ℕ,
        (¬ P z ∧ ∀ u : I → ℕ, (∀ i, u i ≤ z i) → u ≠ z → P u) →
          (univ.filter (fun i => 0 < z i)).card ≤ k :=
  by
    classical
    exact Recovery.min_mixed A k down

/-- Zero-row tests suffice exactly when all allowed policies accept every vector. -/
theorem zero_tests {I : Type}
    (A : ((I → ℕ) → Prop) → Prop)
    (down : ∀ P, A P → ∀ z y : I → ℕ, (∀ i, z i ≤ y i) → P y → P z) :
    (∀ (X : Type) (q : X → I → ℕ) (p : X → (I → ℕ) → Prop) (s : Finset X),
      (∀ x ∈ s, A (p x) ∨ (∀ z, p x z)) →
      (∀ t ⊆ s, t.card ≤ 0 →
        ∃ z : I → ℕ, ∀ x ∈ t, p x z ∧ ∀ i, q x i ≤ z i) →
      ∃ z : I → ℕ, ∀ x ∈ s, p x z ∧ ∀ i, q x i ≤ z i) ↔
      ∀ P, A P → ∀ z, P z :=
  Recovery.mixed_zero_iff A down

/-- Which supports occur among coordinatewise minimal integer violations?
Multiplicities are unrestricted. Delete a cheapest positive coordinate
from the proposed support and test the sum of the remaining unit prices. -/
theorem minimal_budget_supports {I : Type} [Fintype I] [DecidableEq I]
    (w : I → ℕ) (B : ℕ) (s : Finset I) :
    (∃ z : I → ℕ,
      (B < ∑ i, w i * z i) ∧
      (∀ u : I → ℕ, (∀ i, u i ≤ z i) → u ≠ z → (∑ i, w i * u i) ≤ B) ∧
      univ.filter (fun i => 0 < z i) = s) ↔
    ∃ j ∈ s, 0 < w j ∧ (∀ i ∈ s, w j ≤ w i) ∧ (∑ i ∈ s.erase j, w i) ≤ B :=
  by
    simpa only [Recovery.MinimalBad,Recovery.Budget,Recovery.supp,not_le,and_assoc]
      using Recovery.min_supports w B s

/-- Exact cutoff, simultaneously for every budget. When more than k
prices are positive, a single set of k+1 lightest positive coordinates
suffices. The strict inequality fixes the boundary case and allows ties. -/
theorem uniform_budget_tests {I : Type} [Fintype I] [DecidableEq I]
    (w : I → ℕ) (k : ℕ) :
    ((univ.filter (fun i => 0 < w i)).card ≤ k ∧
      ∀ B : ℕ, (∀ (X : Type) (q : X → I → ℕ) (s : Finset X),
          (∀ t ⊆ s, t.card ≤ k →
            ∃ z : I → ℕ, (∑ i, w i * z i) ≤ B ∧ ∀ x ∈ t, ∀ i, q x i ≤ z i) →
          ∃ z : I → ℕ, (∑ i, w i * z i) ≤ B ∧ ∀ x ∈ s, ∀ i, q x i ≤ z i)) ∨
    (∃ s : Finset I, ∃ j ∈ s, s.card = k+1 ∧ 0 < w j ∧ (∀ i ∈ s, w j ≤ w i) ∧
      (∀ i ∈ s, ∀ b : I, b ∉ s → 0 < w b → w i ≤ w b) ∧
      (∀ B : ℕ, (∀ (X : Type) (q : X → I → ℕ) (s : Finset X),
          (∀ t ⊆ s, t.card ≤ k →
            ∃ z : I → ℕ, (∑ i, w i * z i) ≤ B ∧ ∀ x ∈ t, ∀ i, q x i ≤ z i) →
          ∃ z : I → ℕ, (∑ i, w i * z i) ≤ B ∧ ∀ x ∈ s, ∀ i, q x i ≤ z i) ↔
        B < ∑ i ∈ s.erase j, w i)) :=
  Recovery.uniform_prefix w k

end Elastic

#print axioms Elastic.fixed_tests
#print axioms Elastic.row_tests
#print axioms Elastic.zero_tests
#print axioms Elastic.minimal_budget_supports
#print axioms Elastic.uniform_budget_tests
