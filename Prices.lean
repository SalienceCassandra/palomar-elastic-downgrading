module
public import Width
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The exact test size for an integer linear cap
An obstruction uses positively priced coordinates. Removing the cheapest
one leaves an affordable set. Conversely the cheapest coordinate alone
can absorb the unused budget before the next unit forces failure.
-/
@[expose] public section
namespace Elastic.Recovery
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def Budget (w : I → ℕ) (B : ℕ) (z : I → ℕ) := (∑ i, w i * z i) ≤ B

def Cut (w : I → ℕ) (B k : ℕ) : Prop :=
  ∀ (s : Finset I) (j : I), j ∈ s → 0 < w j → (∀ i ∈ s, w j ≤ w i) →
    (∑ i ∈ s.erase j, w i) ≤ B → s.card ≤ k

omit [DecidableEq I] in
theorem budget_down (w : I → ℕ) (B : ℕ) (z y : I → ℕ) (h : ∀ i, z i ≤ y i) :
    Budget w B y → Budget w B z :=
  fun hy => (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left (w i) (h i)).trans hy

theorem keep_cost (w v : I → ℕ) (s : Finset I) :
    (∑ i, w i * keep v s i) = ∑ i ∈ s, w i * v i := by
  rw [← sum_subset (subset_univ s) (f := fun i => w i * keep v s i)
    (fun i _ h => by simp [keep,h])]
  exact sum_congr rfl fun i h => by simp [keep,h]

theorem budget_obstruction (w : I → ℕ) (B : ℕ) (v : I → ℕ) (s : Finset I) :
    Obstruction (Budget w B) v s ↔
    B < (∑ i ∈ s, w i * v i) ∧ ∀ j ∈ s, (∑ i ∈ s.erase j, w i * v i) ≤ B := by
  simp [Obstruction,Budget,keep_cost]

/-- A support is critical for some multiplicities precisely when it
passes the test on the right. The budget may be zero. -/
theorem supports (w : I → ℕ) (B : ℕ) (s : Finset I) :
    (∃ v, Obstruction (Budget w B) v s) ↔
    ∃ j ∈ s, 0 < w j ∧ (∀ i ∈ s, w j ≤ w i) ∧ (∑ i ∈ s.erase j, w i) ≤ B := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨big,del⟩ := (budget_obstruction w B v s).mp h
    have hn : s.Nonempty := by
      by_contra a
      simp [not_nonempty_iff_eq_empty.mp a] at big
    have paid : ∀ i ∈ s, 0 < w i ∧ 0 < v i := by
      intro i hi
      have eq := add_sum_erase s (fun a => w a * v a) hi
      have v' := del i hi
      have pos : 0 < w i * v i := by omega
      exact ⟨Nat.pos_of_mul_pos_right pos,Nat.pos_of_mul_pos_left pos⟩
    obtain ⟨j,hj,minimal⟩ := s.exists_min_image w hn
    refine ⟨j,hj,(paid j hj).1,minimal,le_trans ?_ (del j hj)⟩
    apply Finset.sum_le_sum
    intro i hi
    have pv := (paid i (mem_erase.mp hi).2).2
    simpa using Nat.mul_le_mul_left (w i) pv
  · rintro ⟨j,hj,pos,low,fit⟩
    let R := ∑ i ∈ s.erase j, w i
    let a := (B - R)/w j + 1
    let v := fun i => if i = j then a else 1
    have h0 : R ≤ B := fit
    have upper : w j * a + R ≤ B + w j := by
      have d := Nat.div_mul_le_self (B - R) (w j)
      unfold a
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (w j) ((B-R)/w j)]
      omega
    have strict : B < w j * a + R := by
      have d := Nat.lt_mul_div_succ (B - R) pos
      unfold a
      omega
    have total : (∑ i ∈ s, w i * v i) = w j * a + R := by
      rw [← add_sum_erase s (fun i => w i * v i) hj]
      have same : (∑ i ∈ s.erase j, w i * v i) = R := by
        exact sum_congr rfl fun i h => by simp [v,(mem_erase.mp h).1]
      rw [same]; simp [v]
    refine ⟨v,(budget_obstruction w B v s).mpr ⟨by omega,?_⟩⟩
    intro i hi
    have minp : w j ≤ w i * v i := by
      have h : 1 ≤ v i := by
        unfold v a
        split
        · exact Nat.le_add_left 1 _
        · exact le_rfl
      exact (low i hi).trans (by simpa using Nat.mul_le_mul_left (w i) h)
    have eq := add_sum_erase s (fun x => w x * v x) hi
    omega

theorem price_criterion (w : I → ℕ) (B k : ℕ) : Local (Budget w B) k ↔ Cut w B k := by
  rw [criterion _ _ (budget_down w B)]
  constructor
  · intro h s j hj pos low fit
    obtain ⟨v,hv⟩ := (supports w B s).mpr ⟨j,hj,pos,low,fit⟩
    exact h v s hv
  · intro h v s hv
    obtain ⟨j,hj,pos,low,fit⟩ := (supports w B s).mp ⟨v,hv⟩
    exact h s j hj pos low fit

end Elastic.Recovery
