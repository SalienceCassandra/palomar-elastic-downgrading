module
public import Width
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Row-dependent policies cost exactly one additional check

A row carries a demand and an admissibility predicate. An unrestricted
row is permitted independently of the designated family. This lets one
isolate the predicate being tested without adding a second constraint.
-/
@[expose] public section
namespace Elastic.Recovery
open Finset
variable {I : Type}

/-- Every subsystem of at most h rows can be checked on its own.
Each witness must meet all demands and policies in that subsystem. -/
def Mixed (A : ((I → ℕ) → Prop) → Prop) (h : ℕ) : Prop :=
  ∀ (X : Type) (q : X → I → ℕ) (p : X → (I → ℕ) → Prop) (s : Finset X),
    (∀ x ∈ s, A (p x) ∨ (∀ z, p x z)) →
    (∀ t ⊆ s, t.card ≤ h → ∃ z : I → ℕ, ∀ x ∈ t, p x z ∧ ∀ i, q x i ≤ z i) →
      ∃ z : I → ℕ, ∀ x ∈ s, p x z ∧ ∀ i, q x i ≤ z i

/-- Put one selected policy on a new zero-demand row. Its presence
leaves room for at most k original rows. Without that row all policies
are unrestricted and the pointwise maximum meets every demand. -/
theorem Mixed.local_of_mem {A : ((I → ℕ) → Prop) → Prop} {k : ℕ}
    (H : Mixed A (k+1)) {P : (I → ℕ) → Prop} (hP : A P) : Local P k := by
  intro X q s small
  let Q : Option X → I → ℕ := fun o => o.elim (fun _ => 0) q
  let R : Option X → (I → ℕ) → Prop := fun o => o.elim P (fun _ _ => True)
  have allowed : ∀ x ∈ insertNone s, A (R x) ∨ (∀ z, R x z) := by
    intro x _
    cases x with
    | none => exact Or.inl hP
    | some _ => exact Or.inr (fun _ => trivial)
  have test : ∀ t ⊆ insertNone s, t.card ≤ k+1 →
      ∃ z : I → ℕ, ∀ x ∈ t, R x z ∧ ∀ i, Q x i ≤ z i := by
    intro t sub ht
    by_cases h : none ∈ t
    · have sub' : eraseNone t ⊆ s := fun _ hx =>
        some_mem_insertNone.mp (sub (mem_eraseNone.mp hx))
      have bound : (eraseNone t).card ≤ k := by
        rw [card_eraseNone_of_mem h]
        omega
      obtain ⟨z,hz,ok⟩ := small (eraseNone t) sub' bound
      refine ⟨z,?_⟩
      intro x hx
      cases x with
      | none => exact ⟨hz,fun _ => Nat.zero_le _⟩
      | some a => exact ⟨trivial,ok a (mem_eraseNone.mpr hx)⟩
    · refine ⟨fun i => t.sup (fun x => Q x i),?_⟩
      intro x hx
      refine ⟨?_, fun i => Finset.le_sup (f := fun y => Q y i) hx⟩
      cases x with
      | none => exact (h hx).elim
      | some _ => trivial
  obtain ⟨z,hz⟩ := H (Option X) Q R (insertNone s) allowed test
  exact ⟨z,(hz none none_mem_insertNone).1,
    fun x hx => (hz (some x) (some_mem_insertNone.mpr hx)).2⟩

/-- For each fixed policy, add its own row when checking small systems.
Then take the least vector meeting the demands. It passes every policy
by downward closure. This direction needs no extra row in the input. -/
theorem mixed_of_local {A : ((I → ℕ) → Prop) → Prop} {k : ℕ}
    (down : ∀ P, A P → ∀ z y : I → ℕ, (∀ i, z i ≤ y i) → P y → P z)
    (H : ∀ P, A P → Local P k) : Mixed A (k+1) := by
  classical
  intro X q p s allowed small
  let z := fun i => s.sup (fun x => q x i)
  refine ⟨z,?_⟩
  intro x hx
  refine ⟨?_,fun i => Finset.le_sup (f := fun y => q y i) hx⟩
  rcases allowed x hx with hp|free
  · have check : ∀ t ⊆ s, t.card ≤ k →
        ∃ y : I → ℕ, p x y ∧ ∀ b ∈ t, ∀ i, q b i ≤ y i := by
      intro t sub ht
      have bound := (card_insert_le x t).trans (Nat.add_le_add_right ht 1)
      obtain ⟨y,hy⟩ := small (insert x t) (insert_subset hx sub) bound
      exact ⟨y,(hy x (mem_insert_self x t)).1,
        fun b hb => (hy b (mem_insert_of_mem hb)).2⟩
    obtain ⟨y,hy,meet⟩ := H (p x) hp X q s check
    exact down (p x) hp z y (fun i => Finset.sup_le (fun b hb => meet b hb i)) hy
  · exact free z

/-- The sharp shift holds for arbitrary coordinate types, even at k = 0.
There is no nonemptiness requirement on the policy class or the row set. -/
theorem mixed_iff (A : ((I → ℕ) → Prop) → Prop) (k : ℕ)
    (down : ∀ P, A P → ∀ z y : I → ℕ, (∀ i, z i ≤ y i) → P y → P z) :
    Mixed A (k+1) ↔ ∀ P, A P → Local P k :=
  ⟨fun h _ hp => Mixed.local_of_mem h hp, mixed_of_local down⟩

end Elastic.Recovery
