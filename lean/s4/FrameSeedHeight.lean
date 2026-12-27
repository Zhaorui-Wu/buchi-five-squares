import FrameSeed
import FrameSplitting

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Window.NF Window.NF.RR NumberField Module Buchi.S3 MordellPlaneCurves.AbcStatement
local notation "PS" => PowerSeries AA
variable {E : IntermediateField ℚ AA} [NumberField E] {m : Mark AA D}
    {l : ℝ} {e : D →ₐ[AA] LaurentSeries AA} {r w : PS}

variable {K : IntermediateField ℚ AA} [NumberField K] {q : valuationSubringInProof AA D}
local notation "inc" => IntermediateField.inclusion

theorem growHeight {i j : ℕ} (hij : i ≤ j) (hl : 1 ≤ l) :
    (B:ℝ)^i*l ≤ (B:ℝ)^j*l := by
  have hB : (1:ℝ) ≤ B := by exact_mod_cast (by decide : 1 ≤ B)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hij) (by linarith)

theorem seedDiff {a b : E} (hl : 1 ≤ l)
    (ha : absoluteLogHeight a ≤ (B:ℝ)^68*l)
    (hb : absoluteLogHeight b ≤ (B:ℝ)^68*l) :
    absoluteLogHeight (a-b) ≤ (B:ℝ)^69*l := by
  have hd : 0 < (finrank ℚ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  have h₁ := (div_le_iff₀ hd).mp ha
  have h₂ := (div_le_iff₀ hd).mp hb
  have h₃ := Height.logHeight₁_sub_le a b
  rw [NumberField.totalWeight_eq_finrank] at h₃
  have hB : (3:ℝ) ≤ B := by exact_mod_cast (by decide : 3 ≤ B)
  have h4 : 1 ≤ (B:ℝ)^68*l :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hl
  have hh := mul_le_mul_of_nonneg_left
    (show Real.log 2 ≤ (B:ℝ)^68*l by linarith [Real.log_two_lt_d9]) hd.le
  apply le_trans (b := 3*((B:ℝ)^68*l))
  · apply (div_le_iff₀ hd).mpr
    linarith only [h₁,h₂,h₃,hh]
  · rw [show (B:ℝ)^69*l = B*((B:ℝ)^68*l) by ring]
    exact mul_le_mul_of_nonneg_right hB (by linarith)


omit [submoduleInProof_4 AA D] in
theorem Seed.split_height (f : Seed E P u v q l) (hl : 1 ≤ l) (j : E ≤ K)
    {r s t : K}
    (hs : r+s+t = -(inc j (f.b:E)))
    (hp : r*s+r*t+s*t = inc j ((f.a:E)*(f.c:E)))
    (ht : r*s*t = -(inc j ((f.a:E)^2*(f.d:E)))) :
    ∀ w ∈ ({r,s,t} : Set K), IsIntegral ℤ w ∧ absoluteLogHeight w ≤ (B:ℝ)^68*l := by
  let _ := (inc j).toRingHom.toAlgebra
  rw [map_mul] at hp
  rw [map_mul,map_pow] at ht
  intro w hw
  exact frame_root f.a f.b f.c f.d w hl f.deg f.ha f.hb f.hc f.hd
    (vieta_zero hs hp ht w hw)

omit [submoduleInProof_4 AA D] in
theorem Seed.generators (f : Seed E P u v q l) (hl : 1 ≤ l) (j : E ≤ K)
    {r s t : K}
    (h : ∀ w ∈ ({r,s,t} : Set K), IsIntegral ℤ w ∧ absoluteLogHeight w ≤ (B:ℝ)^68*l) :
    ∀ z ∈ (inc j '' f.gen ∪ {r,s,t}), absoluteLogHeight z ≤ (B:ℝ)^75*l := by
  rintro z (⟨w,hw,rfl⟩|hz)
  · rw [height_inclusion]; exact f.height _ hw
  · exact (h _ hz).2.trans (growHeight (by decide) hl)

#print axioms Seed.split_height
#print axioms Seed.generators
end
end Buchi.S4
