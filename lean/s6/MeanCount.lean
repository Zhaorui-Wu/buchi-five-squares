import MeanGrid
import MeanSelect
import MeanIncCore
import TailCuts

open Buchi.S6.Tail Buchi.S6.Lattice

namespace Buchi.S6.Mean
noncomputable section

variable (p : ℕ) [Fact p.Prime]

private theorem lower (d a : Finset Vec)
    (h : ∀ v ∈ d, (splitGap p (pairEnc v).2).1 ∈ a) :
    d.card ≤ a.card * (fibres p).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (encodePoint p) ?_ (encodePoint_inj p).injOn
  intro v hv
  exact Finset.mem_product.mpr ⟨h v hv, (mem_fibres p (encodePoint p v).2).mpr
    (splitGap_cells p (pairEnc v).2)⟩

private theorem upper (d a : Finset Vec)
    (h : ∀ v ∈ a, ∀ r ∈ cells p, ∀ σ : Perms, pairDec (σ, mergeGap p (v,r)) ∈ d) :
    a.card * (fibres p).card ≤ d.card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (decodePoint p) ?_ (upper_inj p)
  intro v hv
  obtain ⟨ha,hf⟩ := Finset.mem_product.mp (show v ∈ a ×ˢ fibres p from hv)
  exact h v.1 ha v.2.2 ((mem_fibres p v.2).mp hf) v.2.1

theorem grid_size :
    (size p+42).choose 42 ≤ (arrays p).card * (fibres p).card ∧
    (arrays p).card * (fibres p).card ≤ (size p+882*p^21+42).choose 42 := by
  have hc := indexed_card unpack unpack_inj unpack_surj (arrays p)
    (fun a h => ((arrays_iff p a).mp h).1)
  have he (v : Vec) : v ∈ indexed unpack unpack_inj (arrays p) ↔
      (∑ i, v i * wgt p i) ≤ size p := by
    rw [indexed_iff, arrays_iff, wgt_sum, and_iff_right (unpack_blank v)]
    rfl
  rw [← hc, ← dots_card, ← dots_card]
  constructor
  · apply lower
    intro v hv
    rw [he]
    exact (split_energy p _).trans ((enc_sum v).le.trans (mem_dots.mp hv))
  · apply upper
    intro v hv r hr σ
    rw [mem_dots, pair_sum]
    exact (merge_energy p (v,r) hr).trans (Nat.add_le_add_right ((he v).mp hv) _)

private theorem box_mem {α : Type} (d : Finset (α → ℕ)) (s t : Finset α) (u v : ℕ)
    (z : α → ℕ) :
    z ∈ boxSet d s t u v ↔ z ∈ d ∧ s.sup z ≤ u ∧ t.sup z ≤ v := by
  simp only [boxSet, Finset.mem_filter, Finset.sup_le_iff]

theorem grid_box (u v : ℕ) :
    boxCount (size p) u v ≤ (selectGrid p u v).card * (fibres p).card ∧
    (selectGrid p u v).card * (fibres p).card ≤
      boxCount (size p + 882*p^21) (u+42*p^21) (v+42*p^21) := by
  unfold boxCount
  constructor
  · apply lower
    intro z hz
    rw [box_mem, mem_dots] at hz
    rw [mem_selectGrid]
    exact ⟨(split_energy p _).trans ((enc_sum z).le.trans hz.1),
      (split_mass p _ _).trans ((enc_front z).le.trans hz.2.1),
      (split_mass p _ _).trans ((enc_back z).le.trans hz.2.2)⟩
  · apply upper
    intro z hz r hr σ
    rw [mem_selectGrid] at hz
    rw [box_mem, mem_dots, pair_sum, pair_front, pair_back]
    exact ⟨(merge_energy p (z,r) hr).trans (Nat.add_le_add_right hz.1 _),
      (merge_mass p front (z,r) hr).trans (Nat.add_le_add_right hz.2.1 _),
      (merge_mass p frontᶜ (z,r) hr).trans (Nat.add_le_add_right hz.2.2 _)⟩

#print axioms grid_size
#print axioms grid_box
end
end Buchi.S6.Mean
