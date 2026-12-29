module
public import Anchored

/-! The only zero-cost case for row-dependent policies is the absence
of any actual restriction. All positive test sizes admit a single criterion. -/
@[expose] public section
namespace Elastic.Recovery
open Finset
variable {I : Type}

theorem mixed_zero_iff (A : ((I → ℕ) → Prop) → Prop)
    (down : ∀ P, A P → ∀ z y : I → ℕ, (∀ i, z i ≤ y i) → P y → P z) :
    Mixed A 0 ↔ ∀ P, A P → ∀ z, P z := by
  constructor
  · intro h P hp z
    have check : ∀ t ⊆ ({()} : Finset Unit), t.card ≤ 0 →
        ∃ y : I → ℕ, ∀ _x ∈ t, P y ∧ ∀ i, z i ≤ y i := by
      intro t _ n
      rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero n)]
      exact ⟨z,by simp⟩
    obtain ⟨y,hy⟩ := h Unit (fun _ => z) (fun _ => P) {()}
      (fun _ _ => Or.inl hp) check
    obtain ⟨ok,le⟩ := hy () (mem_singleton_self _)
    exact down P hp z y le ok
  · intro h X q p s allowed _
    refine ⟨fun i => s.sup fun x => q x i,?_⟩
    intro x hx
    exact ⟨(allowed x hx).elim (fun hp => h (p x) hp _) (fun free => free _),
      fun i => Finset.le_sup (f := fun y => q y i) hx⟩

theorem anchored_criterion [Fintype I] [DecidableEq I]
    (A : ((I → ℕ) → Prop) → Prop) (k : ℕ)
    (down : ∀ P, A P → ∀ z y : I → ℕ, (∀ i, z i ≤ y i) → P y → P z) :
    Mixed A (k+1) ↔ ∀ P, A P → ∀ v s, Obstruction P v s → s.card ≤ k := by
  rw [mixed_iff A k down]
  exact forall_congr' fun P => forall_congr' fun h => criterion P k (down P h)

end Elastic.Recovery
