import MeanIncCore
import MeanShift

namespace Buchi.S6.Mean
noncomputable section
open Finset Buchi.S6.Tail

private theorem group (S : Finset (Fin 42)) (hS : S.card = 21) (f : ℕ → ℝ) :
    (∑ s ∈ S.powerset, (-1:ℝ)^s.card * f s.card) =
      ∑ i ∈ range 22, (-1:ℝ)^i * (Nat.choose 21 i : ℝ) * f i := by
  rw [sum_powerset, hS]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_powersetCard i S (fun l => (-1:ℝ)^l * f l), hS, nsmul_eq_mul]
  ring

/-- Exact finite box count, including displacements larger than n (the
corresponding binomial coefficient vanishes). -/
theorem boxCount_eq (n u v : ℕ) :
    (boxCount n u v : ℝ) = ∑ i ∈ range 22, ∑ j ∈ range 22,
      (-1:ℝ)^i * (Nat.choose 21 i : ℝ) * (-1:ℝ)^j * (Nat.choose 21 j : ℝ) *
        (Nat.choose (n+42-(i*(u+1)+j*(v+1))) 42 : ℝ) := by
  have hf : front.card = 21 := by decide +kernel
  have hb : frontᶜ.card = 21 := by rw [card_compl, hf]; decide
  let f (i j : ℕ) : ℝ := (Nat.choose (n+42-(i*(u+1)+j*(v+1))) 42 : ℝ)
  rw [box_powersets]
  calc
    _ = ∑ s ∈ front.powerset, (-1:ℝ)^s.card *
        (∑ t ∈ frontᶜ.powerset, (-1:ℝ)^t.card * f s.card t.card) := by
      refine sum_congr rfl fun s hs =>
        congrArg (fun z : ℝ => (-1)^s.card * z) (sum_congr rfl fun t ht => ?_)
      have he := displacement_iff (mem_powerset.mp hs) (mem_powerset.mp ht) u v
      have h := shift_count n (displacement s t u v)
      have hs' : ((dots n).filter fun a => ∀ i, displacement s t u v i ≤ a i) =
          shiftedSet (dots n) s t u v := by
        ext a
        simp only [shiftedSet, mem_filter, he]
      rw [hs', displacement_sum] at h
      rw [h]
    _ = _ := by
      rw [group front hf (fun i => ∑ t ∈ frontᶜ.powerset, (-1:ℝ)^t.card * f i t.card)]
      refine sum_congr rfl fun i _ => ?_
      rw [group frontᶜ hb (f i), mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [f, mul_assoc]

#print axioms boxCount_eq
end
end Buchi.S6.Mean
