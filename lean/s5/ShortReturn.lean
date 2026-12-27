import InputBad
import ShiftKernel
import ShiftKernelBound
import ShiftEval

open Buchi.S4.Window
namespace Buchi.S5.Input
noncomputable section
local notation "D" => Buchi.S10.degreeCap

theorem shift_transfer {d : ℕ} (Q : Fin (d+1) → Fin (d+1) → ℤ)
    (x y z : ℤ) (h : x-z ∣ shiftEval Q z y) : x-z ∣ shiftEval Q x y := by
  suffices hh : x-z ∣ shiftEval Q x y - shiftEval Q z y from
    (dvd_sub_left h).mp hh
  unfold shiftEval
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro a _
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun b _ => ?_
  rw [← sub_mul, ← mul_sub]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow x z _) _) _

/-- A rectangular version of the short relation in §2.
Its separate degree caps sum to the required 8 M. -/
def Short (Y : Roots) (H : ℕ) : Prop :=
  ∃ Q : Fin (4*M+1) → Fin (4*M+1) → ℤ, Q ≠ 0 ∧
    (∀ a b, |(Q a b : ℝ)| ≤ Real.exp (dy 194 ^ 4 * (1 + 4*c*Real.log H))) ∧
    shiftEval Q (T Y) (S Y) = 0

theorem short_of_large (hp : Buchi.S11.Source06.PrimeBudget) {Y : Roots} {H : ℕ}
    (hY : RootBounds Y H) (hT : T Y ≠ 4) (hH : tower 216 ≤ H) : Short Y H := by
  choose P hn hd hc hv using all_bad hp hY hT hH
  have hz : 0 ≤ 4*c*Real.log H := by
    have : 0 < c := inv_pos.mpr (dy_pos C)
    exact mul_nonneg (by positivity) hY.log_pos.le
  have hdeg (i) : (P i).natDegree + (4*M-2*D) ≤ 4*M :=
    (Nat.add_le_add_right (hd i) _).trans_eq (Nat.add_sub_of_le (by decide +kernel))
  obtain ⟨Q,hq,hb,hv'⟩ := shift_kernel (24*M) (4*M) (4*M-2*D) P _
    (Real.one_le_exp_iff.mpr hz) shift_dimensions.1 shift_dimensions.2 hn hdeg hc
  have hbound (a b) := (hb a b).trans (shift_kernel_height _ hz)
  refine ⟨Q,hq,hbound,shift_eval_zero hH hY Q hbound ?_ ?_⟩
  · intro i hi hu
    simpa only [Int.cast_sub,Int.cast_natCast] using (shift_budget hY hT hH i hi hu).1
  · intro i hi hu
    let f : Fin (24*M) := ⟨i-1,by omega⟩
    have he : (f.val:ℤ)+1 = (i:ℤ) := by dsimp [f]; omega
    apply shift_transfer
    rw [← he]
    exact dvd_trans (hv f) (hv' f (S Y))

#print axioms short_of_large
end
end Buchi.S5.Input
