module
public import Prices
public import Boundary

/-!
# From coordinate deletion to unit-sensitive minimality

Deletion and decrement are different for integers. We show that the
two kinds of obstructions have exactly the same possible supports.
-/
@[expose] public section
namespace Elastic.Recovery
open Finset
variable {I : Type} [Fintype I]

def MinimalBad (P : (I → ℕ) → Prop) (z : I → ℕ) : Prop :=
  ¬ P z ∧ ∀ u : I → ℕ, (∀ i, u i ≤ z i) → u ≠ z → P u

def supp (z : I → ℕ) : Finset I := univ.filter (fun i => 0 < z i)

/-- Descend without assuming the rejected set is finite or bounded. -/
theorem descend (P : (I → ℕ) → Prop) (v : I → ℕ) (bad : ¬ P v) :
    ∃ z, (∀ i, z i ≤ v i) ∧ MinimalBad P z := by
  classical
  have h : ∃ n : ℕ, ∃ z : I → ℕ, (∀ i, z i ≤ v i) ∧ ¬ P z ∧ (∑ i, z i) = n :=
    ⟨_,v,fun _ => le_rfl,bad,rfl⟩
  obtain ⟨z,hz,b,e⟩ := Nat.find_spec h
  refine ⟨z,hz,b,?_⟩
  intro u hu ne
  by_contra f
  have m : Nat.find h ≤ ∑ i, u i :=
    Nat.find_min' h ⟨u,fun i => (hu i).trans (hz i),f,rfl⟩
  have l : ∑ i, u i < ∑ i, z i := by
    apply sum_lt_sum (fun i _ => hu i)
    by_contra! no
    exact ne (funext fun i => Nat.le_antisymm (hu i) (no i (mem_univ i)))
  omega

variable [DecidableEq I]

theorem exact_support (P : (I → ℕ) → Prop)
    (down : ∀ z y : I → ℕ, (∀ i, z i ≤ y i) → P y → P z) (s : Finset I) :
    (∃ z, MinimalBad P z ∧ supp z = s) ↔ ∃ v, Obstruction P v s := by
  constructor
  · rintro ⟨z,⟨bad,minimal⟩,rfl⟩
    have same : keep z (supp z) = z := by
      funext i
      by_cases a : 0 < z i
      · simp [keep,supp,a]
      · simp [keep,supp,Nat.eq_zero_of_le_zero (Nat.le_of_not_lt a)]
    refine ⟨z,by rwa [same],fun j hj => ?_⟩
    apply minimal
    · intro i
      have e := keep_mono z (erase_subset j (supp z)) i
      rwa [same] at e
    · intro e
      have f := congrFun e j
      have pos := (mem_filter.mp hj).2
      simp [keep] at f
      omega
  · rintro ⟨v,bad,h⟩
    obtain ⟨z,le,m⟩ := descend P _ bad
    refine ⟨z,m,?_⟩
    ext j
    simp only [supp,mem_filter,mem_univ,true_and]
    constructor
    · intro a
      by_contra nj
      have l := le j
      simp [keep,nj] at l
      omega
    · intro hj
      by_contra! low
      refine m.1 (down _ _ ?_ (h j hj))
      intro i
      by_cases e : i = j
      · subst i
        exact low.trans (Nat.zero_le _)
      · simpa [keep,e] using le i

theorem min_criterion (P : (I → ℕ) → Prop) (k : ℕ)
    (down : ∀ z y : I → ℕ, (∀ i, z i ≤ y i) → P y → P z) :
    Local P k ↔ ∀ z, MinimalBad P z → (supp z).card ≤ k := by
  rw [criterion P k down]
  constructor
  · intro h z hz
    obtain ⟨v,hv⟩ := (exact_support P down (supp z)).mp ⟨z,hz,rfl⟩
    exact h v _ hv
  · intro h v s hs
    obtain ⟨z,hz,rfl⟩ := (exact_support P down s).mpr ⟨v,hs⟩
    exact h z hz

theorem min_mixed (A : ((I → ℕ) → Prop) → Prop) (k : ℕ)
    (down : ∀ P, A P → ∀ z y : I → ℕ, (∀ i, z i ≤ y i) → P y → P z) :
    Mixed A (k+1) ↔ ∀ P, A P → ∀ z, MinimalBad P z → (supp z).card ≤ k := by
  rw [mixed_iff A k down]
  exact forall_congr' fun P => forall_congr' fun h => min_criterion P k (down P h)

theorem min_supports (w : I → ℕ) (B : ℕ) (s : Finset I) :
    (∃ z, MinimalBad (Budget w B) z ∧ supp z = s) ↔
    ∃ j ∈ s, 0 < w j ∧ (∀ i ∈ s, w j ≤ w i) ∧ (∑ i ∈ s.erase j, w i) ≤ B :=
  (exact_support _ (budget_down w B) s).trans (supports w B s)
end Elastic.Recovery
