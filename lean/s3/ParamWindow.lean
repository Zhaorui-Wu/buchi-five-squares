import ParamCubic
import ParamHeight
import ParamRes

/-! §3 from normalized integral parametrization data. All three coordinates
are represented by their univariate integer charts, homogenized to a.
The denominator has degree a: the parameter [1:0] is not a pole. -/

open Polynomial Buchi.S4.Window
noncomputable section
namespace Buchi.S3.Param

variable {a H : ℕ} {W U V P : ℤ[X]} {x z r s : ℤ}

private theorem factorBudget (H : ℕ) (ha : a ≤ B) :
    2^a * (((a:ℝ)+1) * Real.exp ((B:ℝ)^47 * L (Real.log H))) ≤
      Real.exp ((B:ℝ)^48 * L (Real.log H)) := by
  have hL := lambda_one (Real.log_natCast_nonneg H)
  have hB : 3 ≤ (B:ℝ) := by exact_mod_cast (show 3 ≤ B by decide)
  have hM : (a:ℝ) ≤ (B:ℝ)^47 * L (Real.log H) :=
    (Nat.cast_le.mpr ha).trans ((le_self_pow₀ (by linarith) (by decide)).trans
      (le_mul_of_one_le_right (by positivity) hL))
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have ht := Real.log_le_sub_one_of_pos (by positivity : 0 < (a:ℝ)+1)
  have h2 := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 from
    by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg (α := ℝ) a)
  have h3 := mul_le_mul_of_nonneg_right hB
    (show 0 ≤ (B:ℝ)^47 * L (Real.log H) by positivity)
  linarith only [ht, h2, h3, hM]

private theorem smallValue (ha : a ≤ B) (hW : W ≠ 0) (hw : W.natDegree = a)
    (hv : point a r s W ≠ 0) (hp : P ∣ W)
    (hm : Real.log |(point a r s W:ℝ)| ≤ 8*a*((B:ℝ)^47 * L (Real.log H))) :
    point P.natDegree r s P ≠ 0 ∧
    Real.log |(point P.natDegree r s P:ℝ)| ≤ (B:ℝ)^49 * L (Real.log H) := by
  have hd := point_dvd (r := r) (s := s) hW hw.le hp
  have hn := ne_zero_of_dvd_ne_zero hv hd
  have he : |point P.natDegree r s P| ≤ |point a r s W| :=
    Int.le_of_dvd (abs_pos.mpr hv) (by simpa using hd)
  refine ⟨hn, le_trans (Real.log_le_log (by positivity) (by exact_mod_cast he)) (hm.trans ?_)⟩
  have hB : 8 ≤ (B:ℝ) := by exact_mod_cast (show 8 ≤ B by decide)
  have hL := lambda_one (Real.log_natCast_nonneg H)
  calc
    _ ≤ (B:ℝ) * B * ((B:ℝ)^47 * L (Real.log H)) := by gcongr
    _ = _ := by ring

open IntermediateField
local notation "K₀" => AlgebraicClosure ℚ

private theorem evalMem (α : K₀) (P : ℤ[X]) : aeval α P ∈ ℚ⟮α⟯ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X,
      IsScalarTower.algebraMap_apply ℤ ℚ K₀]
    exact mul_mem (ℚ⟮α⟯.algebraMap_mem _) (pow_mem (mem_adjoin_simple_self _ _) _)

/-- A single high-degree projected boundary point, even for a repeated
denominator factor, suffices. No separate factor, discriminant, resultant,
height of a divisor, genus data or small right hand side is supplied. -/
theorem parameterWindow
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    (ha : a ≤ B) (hw : W.natDegree = a) (hu : U.natDegree ≤ a) (hv : V.natDegree ≤ a)
    (hb : ∀ t : K₀, aeval t W = 0 → aeval t U ≠ 0 ∨ aeval t V ≠ 0)
    {α : K₀} (hα : aeval α W = 0)
    (hd : 3 ≤ (minpoly ℚ (aeval α U / aeval α V)).natDegree)
    (cw : ∀ i, |(W.coeff i:ℝ)| ≤ Real.exp ((B:ℝ)^47 * L (Real.log H)))
    (cu : ∀ i, |(U.coeff i:ℝ)| ≤ Real.exp ((B:ℝ)^47 * L (Real.log H)))
    (cv : ∀ i, |(V.coeff i:ℝ)| ≤ Real.exp ((B:ℝ)^47 * L (Real.log H)))
    (hrs : IsCoprime r s) (h0 : point a r s W ≠ 0)
    (hx : x * point a r s W = point a r s U)
    (hz : z * point a r s W = point a r s V)
    (hH : (H:ℤ) ≤ z) : H < tower 216 := by
  have hW : W ≠ 0 := by rintro rfl; simp [point] at h0
  obtain ⟨P,hi,hp,he⟩ := rootFactor hW hα
  have hlow : 3 ≤ P.natDegree := hd.trans
    ((projectedDegree (ℚ⟮α⟯.div_mem (evalMem α U) (evalMem α V))).trans
      (parameterDegree hi.ne_zero he))
  have hhigh := (natDegree_le_of_dvd hp hW).trans hw.le
  have hL := lambda_one (Real.log_natCast_nonneg H)
  have hB : 1 ≤ (B:ℝ) := by exact_mod_cast (show 1 ≤ B by decide)
  have hM : (a:ℝ) ≤ (B:ℝ)^47 * L (Real.log H) :=
    (Nat.cast_le.mpr ha).trans ((le_self_pow₀ hB (by decide)).trans
      (le_mul_of_one_le_right (by positivity) hL))
  obtain ⟨hμ,hm⟩ := smallValue ha hW hw h0 hp
    (denominatorBound (by omega) hw hu hv hb hM cw cu cv hrs h0 hx hz)
  have hcoeff (i) := (factor_bound hW hw.le cw hp i).trans (factorBudget H ha)
  rw [point_sum a r s V] at hz
  by_cases h3 : P.natDegree = 3
  · rw [h3] at hμ hm
    exact cubicWindow abc V.coeff hi h3 hcoeff hμ hm ha hH h0 hz (fun i _ => cv i)
  obtain ⟨hs,hdeg⟩ := factorChart hi (by omega)
  exact Thue.binaryWindow mit V.coeff (by omega) (hhigh.trans ha)
    (isHomogeneous_homogenize P) hμ hs hdeg (logSup_le hcoeff (by positivity) _)
    hm rfl ha hH h0 hz (fun i _ => cv i)

#print axioms parameterWindow
end Buchi.S3.Param
