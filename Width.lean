module
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset

/-!
A firm budget applies once to a shared vector. A small test may choose
its own answer. We characterize the universal test size by minimal
failures under deletion of entire coordinates.
-/
@[expose] public section
namespace Elastic.Recovery
open Finset
variable {I : Type}

def Local (P : (I → ℕ) → Prop) (k : ℕ) : Prop :=
  ∀ (X : Type) (q : X → I → ℕ) (s : Finset X),
    (∀ t ⊆ s, t.card ≤ k → ∃ z : I → ℕ, P z ∧ ∀ x ∈ t, ∀ i, q x i ≤ z i) →
    ∃ z : I → ℕ, P z ∧ ∀ x ∈ s, ∀ i, q x i ≤ z i

variable [DecidableEq I]

def keep (v : I → ℕ) (s : Finset I) (i : I) := if i ∈ s then v i else 0

def Obstruction (P : (I → ℕ) → Prop) (v : I → ℕ) (s : Finset I) : Prop :=
  ¬ P (keep v s) ∧ ∀ j ∈ s, P (keep v (s.erase j))

theorem keep_mono (v : I → ℕ) {s t : Finset I} (h : s ⊆ t) (i : I) :
    keep v s i ≤ keep v t i := by
  by_cases a : i ∈ s
  · simp [keep,a,h a]
  · simp [keep,a]

theorem necessary (P : (I → ℕ) → Prop) (k : ℕ)
    (down : ∀ z y : I → ℕ, (∀ i, z i ≤ y i) → P y → P z)
    (test : Local P k) (v : I → ℕ) (s : Finset I) (hs : Obstruction P v s) :
    s.card ≤ k := by
  by_contra! big
  let q := fun (x i : I) => if i = x then v i else 0
  have pass : ∀ t ⊆ s, t.card ≤ k → ∃ z : I → ℕ, P z ∧ ∀ x ∈ t, ∀ i, q x i ≤ z i := by
    intro t ts small
    have ex : ∃ j ∈ s, j ∉ t := by
      by_contra! h
      have a := card_le_card (show s ⊆ t from fun j hj => h j hj)
      omega
    obtain ⟨j,hj,out⟩ := ex
    refine ⟨keep v (s.erase j),hs.2 j hj,?_⟩
    intro x hx i
    by_cases e : i = x
    · subst i
      have ne : x ≠ j := fun eq => out (eq ▸ hx)
      simp [q,keep,ne,ts hx]
    · simp [q,e]
  obtain ⟨z,hz,hq⟩ := test I q s pass
  refine hs.1 (down _ z ?_ hz)
  intro i
  by_cases hi : i ∈ s
  · simpa [keep,q,hi] using hq i hi i
  · simp [keep,hi]

variable [Fintype I]

theorem extract (P : (I → ℕ) → Prop) (v : I → ℕ) (bad : ¬ P v) :
    ∃ s : Finset I, Obstruction P v s := by
  classical
  let candidates := (univ : Finset I).powerset.filter fun t => ¬ P (keep v t)
  have a : univ ∈ candidates := by
    have eq : keep v univ = v := by funext i; simp [keep]
    simp [candidates,eq,bad]
  obtain ⟨s,hs,hmin⟩ := exists_min_image candidates Finset.card ⟨_,a⟩
  refine ⟨s,(mem_filter.mp hs).2,fun j hj => ?_⟩
  by_contra h
  exact (Nat.not_le_of_lt (card_erase_lt_of_mem hj))
    (hmin (s.erase j) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h⟩))

theorem sufficient (P : (I → ℕ) → Prop) (k : ℕ)
    (down : ∀ z y : I → ℕ, (∀ i, z i ≤ y i) → P y → P z)
    (bound : ∀ v s, Obstruction P v s → s.card ≤ k) : Local P k := by
  classical
  intro X q s test
  by_cases sn : s.Nonempty
  · let v := fun i => s.sup fun x => q x i
    refine ⟨v,?_,fun x hx i => le_sup (f := fun y => q y i) hx⟩
    by_contra bad
    obtain ⟨t,ht⟩ := extract P v bad
    have ex : ∀ i : I, ∃ x ∈ s, v i = q x i :=
      fun i => s.exists_mem_eq_sup sn (fun x => q x i)
    choose row mem eq using ex
    have sub : t.image row ⊆ s := image_subset_iff.mpr fun i _ => mem i
    obtain ⟨z,hz,h⟩ := test _ sub (card_image_le.trans (bound v t ht))
    refine ht.1 (down _ z ?_ hz)
    intro i
    by_cases hi : i ∈ t
    · simpa only [keep,hi,↓reduceIte,eq i] using h _ (mem_image_of_mem row hi) i
    · simp [keep,hi]
  · exact test s (Subset.refl _) (by simp [not_nonempty_iff_eq_empty.mp sn])

theorem criterion (P : (I → ℕ) → Prop) (k : ℕ)
    (down : ∀ z y : I → ℕ, (∀ i, z i ≤ y i) → P y → P z) :
    Local P k ↔ ∀ v s, Obstruction P v s → s.card ≤ k :=
  ⟨necessary P k down, sufficient P k down⟩

end Elastic.Recovery
