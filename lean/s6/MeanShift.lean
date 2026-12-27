import TailCuts

namespace Buchi.S6.Mean
open Buchi.S6.Tail

theorem shift_count (n : ℕ) (w : Vec) :
    ((dots n).filter (fun v => ∀ i, w i ≤ v i)).card = (n + 42 - ∑ i, w i).choose 42 := by
  classical
  by_cases h : ∑ i, w i ≤ n
  · have he :
        ((dots n).filter (fun v => ∀ i, w i ≤ v i)) =
        (dots (n - ∑ i, w i)).image (fun v => v + w) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_image, mem_dots]
      constructor
      · rintro ⟨hv, hw⟩
        have e : v - w + w = v := funext fun i => Nat.sub_add_cancel (hw i)
        refine ⟨v - w, ?_, e⟩
        rw [← e] at hv
        simp only [Pi.add_apply, Finset.sum_add_distrib] at hv
        omega
      · rintro ⟨u,hu,rfl⟩
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        exact ⟨by omega, fun i => Nat.le_add_left _ _⟩
    rw [he, Finset.card_image_of_injective _ (fun _ _ heq => add_right_cancel heq),
      dots_card, show n + 42 - ∑ i, w i = (n - ∑ i, w i) + 42 by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hv,hw⟩ := Finset.mem_filter.mp hv
    exact h ((Finset.sum_le_sum (fun i _ => hw i)).trans (mem_dots.mp hv))

#print axioms shift_count
end Buchi.S6.Mean
