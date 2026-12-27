import TailTypes

open Finset
namespace Buchi.S6.Tail

/-- Split each cut at the first l positions. A rare cut uses j ≤ 20
    positions from that block and 42 - j positions from its complement. -/
theorem rare_le (n l : ℕ) (hl : l ≤ n) : (rare n l).card ≤ hyper n l := by
  let pairs (j : ℕ) := (range l).powersetCard j ×ˢ
    ((range n) \ (range l)).powersetCard (42-j)
  let layer (j : ℕ) := (pairs j).image (fun t => t.1 ∪ t.2)
  have hsub : rare n l ⊆ (range 21).biUnion layer := by
    intro s hs
    obtain ⟨hs,hj⟩ := mem_filter.mp hs
    obtain ⟨hsn,hcard⟩ := mem_powersetCard.mp hs
    refine mem_biUnion.mpr ⟨(s ∩ range l).card, mem_range.mpr (by omega), ?_⟩
    refine mem_image.mpr ⟨(s ∩ range l,s \ range l),mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩
    · refine mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hsn (fun _ h => h),?_⟩
      rw [card_sdiff,inter_comm,hcard]
    · ext i
      simp only [mem_union,mem_inter,mem_sdiff]
      tauto
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  apply sum_le_sum
  intro j _
  unfold layer
  apply card_image_le.trans
  rw [show pairs j = _ from rfl,card_product,card_powersetCard,card_powersetCard,
    card_sdiff_of_subset (range_mono hl),card_range,card_range]

#print axioms rare_le
end Buchi.S6.Tail
