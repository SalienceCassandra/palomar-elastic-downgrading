module
public import SortedPrices

/-! The input to the single-prefix test always exists when needed. -/
@[expose] public section
namespace Elastic.Recovery
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Among all suitably sized sets of positive coordinates, choose one
with minimum total price. Exchanging one entry verifies its order. -/
theorem exists_prefix (w : I → ℕ) (k : ℕ)
    (enough : k+1 ≤ (univ.filter (fun i => 0 < w i)).card) :
    ∃ s : Finset I, ∃ j ∈ s, s.card = k+1 ∧ 0 < w j ∧ (∀ i ∈ s, w j ≤ w i) ∧
      (∀ i ∈ s, ∀ b : I, b ∉ s → 0 < w b → w i ≤ w b) := by
  classical
  let a := univ.filter (fun i => 0 < w i)
  obtain ⟨t,sub,n⟩ := exists_subset_card_eq (s := a) enough
  have test : t ∈ powersetCard (k+1) a := mem_powersetCard.mpr ⟨sub,n⟩
  obtain ⟨s,hs,hmin⟩ := exists_min_image _ (fun r => r.sum w) ⟨t,test⟩
  obtain ⟨pos,count⟩ := mem_powersetCard.mp hs
  have ne : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨j,hj,lo⟩ := exists_min_image s w ne
  refine ⟨s,j,hj,count,(mem_filter.mp (pos hj)).2,lo,?_⟩
  intro i hi b out paid
  have decrease : b ∉ s.erase i := fun h => out (mem_erase.mp h).2
  have candidate : insert b (s.erase i) ∈ powersetCard (k+1) a := by
    refine mem_powersetCard.mpr ⟨insert_subset (mem_filter.mpr ⟨mem_univ _,paid⟩)
      ((erase_subset _ _).trans pos),?_⟩
    rw [card_insert_of_notMem decrease,card_erase_of_mem hi]
    omega
  have h := hmin _ candidate
  simp only [sum_insert decrease] at h
  rw [← add_sum_erase s w hi] at h
  omega

/-- Either there is no cutoff or one ordered prefix yields exactly the
same cutoff for all budgets. -/
theorem uniform_prefix (w : I → ℕ) (k : ℕ) :
    ((univ.filter (fun i => 0 < w i)).card ≤ k ∧ ∀ B, Local (Budget w B) k) ∨
    (∃ s : Finset I, ∃ j ∈ s, s.card = k+1 ∧ 0 < w j ∧ (∀ i ∈ s, w j ≤ w i) ∧
      (∀ i ∈ s, ∀ b : I, b ∉ s → 0 < w b → w i ≤ w b) ∧
      (∀ B, Local (Budget w B) k ↔ B < ∑ i ∈ s.erase j, w i)) := by
  by_cases h : (univ.filter (fun i => 0 < w i)).card ≤ k
  · exact Or.inl ⟨h,fun B => few_positive w B k h⟩
  · obtain ⟨s,j,hj,n,pos,lo,light⟩ := exists_prefix w k (by omega)
    exact Or.inr ⟨s,j,hj,n,pos,lo,light,fun B => prefix_criterion w B k s j n hj pos lo light⟩

end Elastic.Recovery
