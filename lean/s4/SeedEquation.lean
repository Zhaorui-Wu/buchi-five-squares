import FrameFromSeed
import SeedRelation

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

def ShortEquation (E : IntermediateField ℚ AA) [NumberField E] (X Y : D) (l : ℝ) : Prop :=
  ∃ c : Fin 6 → E, c 0 ≠ 0 ∧ (∀ i, absoluteLogHeight (c i) ≤ (B:ℝ)^54*l) ∧
    Y^2 = ∑ i, (c i:AA) • seedMonomials X Y i

omit [submoduleInProof_4 AA D] [NumberField E] in
theorem expand_equation {X Y : D} {c : Fin 6 → E}
    (h : Y^2 = ∑ i, (c i:AA) • seedMonomials X Y i) :
    let φ := (algebraMap AA D).comp E.val.toRingHom
    Y^2 = φ (c 0)*X^3 + φ (c 1)*X*Y + φ (c 2)*X^2 + φ (c 3)*Y + φ (c 4)*X + φ (c 5) := by
  rw [h]
  simp [Fin.sum_univ_succ,seedMonomials,Algebra.smul_def,mul_assoc,add_assoc]

omit [submoduleInProof_4 AA D] in
theorem seed_kernel {X Y : D} (hX : PurePole q 2 X) (hY : PurePole q 3 Y)
    {c : Fin 6 → AA} (h : 0 = ∑ i, c i • seedMonomials X Y i) : c = 0 := by
  exact funext (Fintype.linearIndependent_iffₛ.mp (seed_independent hX hY) c 0 (by simpa using h.symm))

#print axioms seed_kernel
#print axioms expand_equation
end
end Buchi.S4
