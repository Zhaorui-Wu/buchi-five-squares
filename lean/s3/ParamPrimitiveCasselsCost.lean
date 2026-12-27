import ParamPrimitiveCasselsSpace
import MordellReturnWindow
import WindowMassBasic

/-! Logarithmic costs of choosing the small isotropic operator. -/
open Buchi.S4.Window Matrix
namespace Buchi.S3.Param
variable {n : Type*} [Fintype n] [DecidableEq n] {l : ℝ}

private theorem costExp (hl : 1 ≤ l) {m : ℕ} (hm : B ≤ B^m) :
    (B:ℝ)+1 ≤ Real.exp ((B:ℝ)^m*l) := by
  have hh : (B:ℝ) ≤ (B:ℝ)^m := by exact_mod_cast hm
  exact (add_le_add_left (hh.trans (le_mul_of_one_le_right (by positivity) hl)) _).trans
    (Real.add_one_le_exp _)

private theorem costAbsorb {N H R : ℝ} (hN : 0 ≤ N) (hH : 0 ≤ H)
    (hn : N ≤ R) (hh : H ≤ R) (hr : 6 ≤ R) :
    3 * (6 * (N^2 * H^2 + 1))^3 * H ≤ R^20 := by
  have hr₀ : 0 ≤ R := by linarith
  have hr₁ : 1 ≤ R^4 := one_le_pow₀ (by linarith)
  calc
    _ ≤ R * (R * (R^2 * R^2 + R^4))^3 * R := by gcongr; linarith
    _ = R * (2 * R^5)^3 * R := by ring
    _ ≤ R * (R * R^5)^3 * R := by gcongr; linarith
    _ = R^20 := by ring

theorem traceSpaceCost {V : Submodule ℚ (Matrix n n ℚ)}
    {G : Fin 3 → Matrix n n ℤ}
    (hl : 1 ≤ l) (hn : Fintype.card n ≤ B+1)
    (hg : ∀ i r s, |(G i r s:ℝ)| ≤ Real.exp ((B:ℝ)^27*l))
    (hspan : Submodule.span ℚ (Set.range (fun i => (G i).map (Int.castRingHom ℚ))) = V)
    (hdim : Module.finrank ℚ V = 3)
    (hex : ∃ A ∈ V, A ≠ 0 ∧ Matrix.trace (A^2) = 0) :
    ∃ T : Matrix n n ℤ, T.map (Int.castRingHom ℚ) ∈ V ∧
      T.map (Int.castRingHom ℚ) ≠ 0 ∧ Matrix.trace ((T.map (Int.castRingHom ℚ))^2) = 0 ∧
      ∀ r s, |(T r s:ℝ)| ≤ Real.exp ((B:ℝ)^29*l) := by
  let R := Real.exp ((B:ℝ)^27*l)
  have hr : (B:ℝ)+1 ≤ R := costExp (m := 27) hl (by decide)
  have hh : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr (Real.exp_pos _).le
  have hG (i r s) : |G i r s| ≤ ⌊R⌋ := by
    apply Int.le_floor.mpr
    rw [Int.cast_abs]
    exact hg i r s
  obtain ⟨T,ht,hne,hz,hB⟩ := traceSpaceSmall hh hG hspan hdim hex
  refine ⟨T,ht,hne,hz,fun i j => ?_⟩
  calc
    _ ≤ 3*(6*((Fintype.card n:ℝ)^2 * (⌊R⌋:ℝ)^2 + 1))^3*(⌊R⌋:ℝ) := by
      exact_mod_cast hB i j
    _ ≤ R^20 := costAbsorb (by positivity) (by positivity)
      (le_trans (by exact_mod_cast hn) hr) (Int.floor_le _)
      (le_trans (by exact_mod_cast (show 6 ≤ B + 1 by decide)) hr)
    _ ≤ _ := by
      unfold R
      rw [← Real.exp_nat_mul,Real.exp_le_exp,←mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show 20*B^27 ≤ B^29 by decide)) (by positivity)

private theorem opPow {T : Matrix n n ℤ} {R : ℝ}
    (hr : 1 ≤ R) (hn : (Fintype.card n:ℝ) ≤ R)
    (ht : ∀ i j, |(T i j : ℝ)| ≤ R) (k : ℕ) :
    ∀ i j, |((T^k) i j:ℝ)| ≤ R^(2*k) := by
  have hr₀ : 0 ≤ R := zero_le_one.trans hr
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply, Int.cast_sum]
    calc
      _ ≤ ∑ _h : n, R^(2*k)*R := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun h _ => ?_))
        rw [Int.cast_mul, abs_mul]
        exact mul_le_mul (ih i h) (ht h j) (by positivity) (by positivity)
      _ = (Fintype.card n:ℝ)*(R^(2*k)*R) := by simp
      _ ≤ R*(R^(2*k)*R) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = R^(2*(k+1)) := by rw [Nat.mul_add, pow_add]; ring

theorem tracePowerWeighted {T : Matrix n n ℤ} {w : n → ℝ}
    (hl : 1 ≤ l) (hn : Fintype.card n ≤ B+1)
    (ht : ∀ i j, |(T i j:ℝ)| ≤ Real.exp ((B:ℝ)^29*l))
    (hw : ∀ i, w i ≤ Real.exp ((B:ℝ)^19*l))
    {k : ℕ} (hk : k ≤ B) (j : n) :
    (∑ i, |((T^k) i j:ℝ)| * w i) ≤ Real.exp ((B:ℝ)^31*l) := by
  let R := Real.exp ((B:ℝ)^29*l)
  have hr : (B:ℝ)+1 ≤ R := costExp (m := 29) hl (by decide)
  have hr' : 1 ≤ R := le_trans (le_add_of_nonneg_left (by positivity)) hr
  have hr₀ : 0 ≤ R := zero_le_one.trans hr'
  have hc : (Fintype.card n:ℝ) ≤ R := le_trans (by exact_mod_cast hn) hr
  have hw' (i) : w i ≤ R := (hw i).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show B^19 ≤ B^29 by decide)) (by positivity)))
  calc
    _ ≤ ∑ _i : n, R^(2*k)*R := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      exact (mul_le_mul_of_nonneg_left (hw' i) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (opPow hr' hc ht k i j) hr₀)
    _ = (Fintype.card n:ℝ)*(R^(2*k)*R) := by simp
    _ ≤ R*(R^(2*k)*R) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = R^(2*k+2) := by rw [pow_add]; ring
    _ ≤ R^(2*B+2) := pow_le_pow_right₀ hr' (by omega)
    _ ≤ _ := by
      unfold R
      rw [← Real.exp_nat_mul,Real.exp_le_exp,←mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show (2*B+2)*B^29 ≤ B^31 by decide)) (by positivity)

open Buchi.S2

theorem tracePowerCost {σ : Type} [DecidableEq σ] {T : Matrix n n ℤ}
    {w : n → MvPolynomial σ ℤ}
    (hl : 1 ≤ l) (hn : Fintype.card n ≤ B+1)
    (ht : ∀ i j, |(T i j:ℝ)| ≤ Real.exp ((B:ℝ)^29*l))
    (hw : ∀ i, coeffMass (w i) ≤ Real.exp ((B:ℝ)^19*l))
    {k : ℕ} (hk : k ≤ B) (j : n) :
    coeffMass (∑ i, MvPolynomial.C ((T^k) i j) * w i) ≤ Real.exp ((B:ℝ)^31*l) := by
  refine (coeffMass_sum ..).trans (le_trans ?_
    (tracePowerWeighted (w := fun i => coeffMass (w i)) hl hn ht hw hk j))
  refine Finset.sum_le_sum fun i _ => (coeffMass_mul _ _).trans ?_
  rw [show coeffMass (MvPolynomial.C ((T^k) i j) : MvPolynomial σ ℤ) = _ from
    coeffMass_monomial (0 : σ →₀ ℕ) ((T^k) i j)]

#print axioms traceSpaceCost
#print axioms tracePowerCost
end Buchi.S3.Param
