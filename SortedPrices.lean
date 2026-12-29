module
public import Prices

/-!
# A single ordered prefix suffices for the budget criterion

Zero prices are ignored. A prefix can be supplied as any set of the
required number of lightest positive coordinates. Ties are unrestricted.
-/
@[expose] public section
namespace Elastic.Recovery
open Finset
variable {I : Type} [DecidableEq I]

/-- Remove the intersection and compare the remaining sums through a
single price separating the two sides. -/
theorem exchange_sum (w : I → ℕ) (t u : Finset I) (size : t.card ≤ u.card)
    (order : ∀ x ∈ t, ∀ y ∈ u, y ∉ t → w x ≤ w y) :
    (∑ x ∈ t, w x) ≤ ∑ y ∈ u, w y := by
  have ht : t ∩ u ⊆ t := inter_subset_left
  have hu : t ∩ u ⊆ u := inter_subset_right
  have n : (t \ (t ∩ u)).card ≤ (u \ (t ∩ u)).card := by
    rw [card_sdiff_of_subset ht,card_sdiff_of_subset hu]
    omega
  rw [← sum_sdiff ht, ← sum_sdiff hu]
  apply Nat.add_le_add_right
  by_cases hn : (t \ (t ∩ u)).Nonempty
  · obtain ⟨x,hx,hm⟩ := exists_max_image _ w hn
    refine (sum_le_card_nsmul _ w (w x) hm).trans (le_trans ?_
      (card_nsmul_le_sum _ w (w x) ?_))
    · simpa only [nsmul_eq_mul,Nat.cast_id] using Nat.mul_le_mul_right (w x) n
    · intro y hy
      obtain ⟨yu,out⟩ := mem_sdiff.mp hy
      exact order x (mem_sdiff.mp hx).1 y yu (fun yt => out (mem_inter.mpr ⟨yt,yu⟩))
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    exact Nat.zero_le _

variable [Fintype I]

/-- There is no obstruction of size k+1 when at most k coordinates have
positive price. This includes the all-free case and the empty index type. -/
theorem few_positive (w : I → ℕ) (B k : ℕ)
    (small : (univ.filter (fun i => 0 < w i)).card ≤ k) : Local (Budget w B) k := by
  rw [price_criterion]
  intro r a _ ha low _
  exact (card_le_card (show r ⊆ univ.filter (fun i => 0 < w i) from fun x hx =>
    mem_filter.mpr ⟨mem_univ x,ha.trans_le (low x hx)⟩)).trans small

/-- If a positive prefix exists, discard a cheapest coordinate from it.
The sum of the remaining k prices is the first budget where locality
at k fails. The inequality is strict, including at k = 0. -/
theorem prefix_criterion (w : I → ℕ) (B k : ℕ) (s : Finset I) (j : I)
    (count : s.card = k+1) (hit : j ∈ s) (pos : 0 < w j)
    (lo : ∀ i ∈ s, w j ≤ w i)
    (light : ∀ i ∈ s, ∀ b : I, b ∉ s → 0 < w b → w i ≤ w b) :
    Local (Budget w B) k ↔ B < ∑ i ∈ s.erase j, w i := by
  rw [price_criterion]
  constructor
  · intro h
    by_contra! affordable
    have n := h s j hit pos lo affordable
    omega
  · intro h r a ha paid low affordable
    by_contra! big
    have reduced : ∃ t : Finset I, t ⊆ r ∧ j ∉ t ∧ k ≤ t.card ∧ (∑ i ∈ t, w i) ≤ B := by
      by_cases hj : j ∈ r
      · refine ⟨r.erase j,erase_subset _ _,notMem_erase _ _,?_,?_⟩
        · rw [card_erase_of_mem hj]
          omega
        · have eq := add_sum_erase r w hj
          have eq' := add_sum_erase r w ha
          have le := low j hj
          omega
      · refine ⟨r.erase a,erase_subset _ _,fun e => hj (mem_erase.mp e).2,?_,affordable⟩
        rw [card_erase_of_mem ha]
        omega
    obtain ⟨t,sub,avoid,n,fits⟩ := reduced
    have size : (s.erase j).card ≤ t.card := by
      rw [card_erase_of_mem hit]
      omega
    have bound : (∑ i ∈ s.erase j, w i) ≤ ∑ i ∈ t, w i := by
      apply exchange_sum w (s.erase j) t size
      intro i hi b hb out
      have ne : b ≠ j := fun e => avoid (e ▸ hb)
      have out' : b ∉ s := fun e => out (mem_erase.mpr ⟨ne,e⟩)
      exact light i (mem_erase.mp hi).2 b out' (paid.trans_le (low b (sub hb)))
    exact (Nat.not_lt.mpr (bound.trans fits)) h

end Elastic.Recovery
