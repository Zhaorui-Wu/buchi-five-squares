import PhysicalDenominator
import PhysicalRotate

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Window.NF NumberField Module Buchi.S3 MordellPlaneCurves.AbcStatement
local notation "PS" => PowerSeries AA
variable {E : IntermediateField ℚ AA} [NumberField E] {m : Mark AA D}
    {l : ℝ} {e : D →ₐ[AA] LaurentSeries AA} {r w : PS}

theorem smallDiff {a b : E} (hl : 1 ≤ l)
    (ha : absoluteLogHeight a ≤ (B:ℝ)^69*l)
    (hb : absoluteLogHeight b ≤ (B:ℝ)^69*l) :
    absoluteLogHeight (a-b) ≤ (B:ℝ)^70*l := by
  have hd : 0 < (finrank ℚ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  have h₁ := (div_le_iff₀ hd).mp ha
  have h₂ := (div_le_iff₀ hd).mp hb
  have h₃ := Height.logHeight₁_sub_le a b
  rw [NumberField.totalWeight_eq_finrank] at h₃
  have hB : (3:ℝ) ≤ B := by exact_mod_cast (by decide : 3 ≤ B)
  have h4 : 1 ≤ (B:ℝ)^69*l :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hl
  have hh := mul_le_mul_of_nonneg_left
    (show Real.log 2 ≤ (B:ℝ)^69*l by linarith [Real.log_two_lt_d9]) hd.le
  apply le_trans (b := 3*((B:ℝ)^69*l))
  · apply (div_le_iff₀ hd).mpr
    linarith only [h₁,h₂,h₃,hh]
  · rw [show (B:ℝ)^70*l = B*((B:ℝ)^69*l) by ring]
    exact mul_le_mul_of_nonneg_right hB (by linarith)

theorem embedBound (a : E) {l : ℝ} (hl : 1 ≤ l) (hd : finrank ℚ E ≤ 6*B)
    (ha : absoluteLogHeight a ≤ (B:ℝ)^70*l) :
    ∀ ψ : E →+* ℂ, ‖ψ a‖ ≤ Real.exp (2*((B:ℝ)^72*l)) := by
  have hl' := zero_le_one.trans hl
  intro ψ
  apply (Window.NF.archHeight a ψ).trans
  apply Real.exp_le_exp.mpr
  have h : (finrank ℚ E:ℝ) ≤ (B:ℝ)^2 :=
    by exact_mod_cast hd.trans (by decide : 6*B ≤ B^2)
  have hh : Height.logHeight₁ a ≤ (B:ℝ)^70*l * (finrank ℚ E:ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr finrank_pos)).mp ha
  apply le_trans (b := (B:ℝ)^72*l) (hh.trans ((mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ (B:ℝ)^70*l)).trans_eq (by ring)))
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem smallRaise {a : E} (hl : 1 ≤ l) (ha : absoluteLogHeight a ≤ (B:ℝ)^69*l) :
    absoluteLogHeight a ≤ (B:ℝ)^70*l := by
  have hB : (1:ℝ) ≤ B := by exact_mod_cast (by decide : 1 ≤ B)
  exact ha.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by decide)) (by linarith))

#print axioms smallDiff
#print axioms embedBound
end
end Buchi.S4
