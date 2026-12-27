import InputValues
import RootWeight
open Buchi.S7 Buchi.S10 Buchi.S11 Buchi.S11.Source06 MvPolynomial
namespace Buchi.S5.Input
noncomputable section
local notation "D" => Buchi.S10.degreeCap
local notation "scale" => (16*(M₁:ℝ))
local notation "c₀" => (invC:ℝ)⁻¹

variable {Y : Roots} {H : ℕ} (m : Witness Y (Real.log H)) (d : Fin 10 → Fin 5 → ℕ)

theorem tests_pos (hd : PairFactors Y d) (a : Fin 10) :
    0 < eval (values m d) (pairs a) := by
  rw [eval_pairs]
  exact_mod_cast hd.u_pos a

theorem tests_coprime (hd : PairFactors Y d) :
    Pairwise (fun a b => IsCoprime (eval (values m d) (pairs a)) (eval (values m d) (pairs b))) := by
  intro a b hab
  rw [eval_pairs,eval_pairs]
  exact (hd.coprime hab).isCoprime

theorem tests_size (hY : RootBounds Y H) (hd : PairFactors Y d) (a : Fin 10) :
    (eval (values m d) (pairs a) : ℝ) ≤ Real.exp (2 * Real.log H) := by
  have he (i : Fin 5) : d a i ≤ H := (Nat.le_of_dvd (hY.pos i) (hd.dvd a i)).trans (hY.upper _)
  have hp : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by have := hY.large; omega)
  rw [eval_pairs,Int.cast_natCast, two_mul, Real.exp_add, Real.exp_log hp, pairU]
  exact_mod_cast Nat.mul_le_mul (he (pairL a)) (he (pairR a))

theorem tests_sum (hd : PairFactors Y d) :
    pairWeight d (Real.log H) =
      ∑ a, intLogHeight (eval (values m d) (pairs a)) / Real.log H := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have hp : (1:ℝ) ≤ pairU d a := by exact_mod_cast (show 1 ≤ pairU d a from hd.u_pos a)
  rw [eval_pairs,intLogHeight,Int.cast_natCast,abs_of_nonneg (by positivity),max_eq_right hp]

theorem tests_lower (hY : RootBounds Y H) (hd : PairFactors Y d) :
    4 + Real.log (Y 0) / Real.log H - 12 / Real.log H ≤ pairWeight d (Real.log H) :=
  (pair_weight Y d H hd (by have := hY.large; omega) hY.pos hY.upper
    (fun i hi => hY.root_lower i (by omega))).1

theorem tests_three (hY : RootBounds Y H) (hd : PairFactors Y d)
    (hl : 12 ≤ Real.log H) : 3 ≤ pairWeight d (Real.log H) := by
  have hp : (1:ℝ) ≤ Y 0 := by exact_mod_cast (show 1 ≤ Y 0 from hY.first_pos)
  have h0 := div_nonneg (Real.log_nonneg hp) hY.log_pos.le
  have h1 := (div_le_one hY.log_pos).mpr hl
  linarith only [h0,h1,tests_lower d hY hd]
#print axioms tests_three
end
end Buchi.S5.Input
