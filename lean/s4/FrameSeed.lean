import FrameExtend
import FrameRoots
import FrameIdentities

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

/-- An un-split cubic over the original field of the selected place. -/
structure Seed (E : IntermediateField ℚ AA) [NumberField E] (P : Plane) (u v : D)
    (q : valuationSubringInProof AA D) (l : ℝ) where
  deg : finrank ℚ E ≤ B
  gen : Set E
  spans : IntermediateField.adjoin ℚ gen = ⊤
  height : ∀ z ∈ gen, absoluteLogHeight z ≤ (B:ℝ)^75*l
  N : Fin (P.degreeOf 0) → Polynomial E
  valN : NumeratorData N l
  pole : PurePole q 2 (sectionValue (planeA P) (planeQ P) v u N)
  a : 𝓞 E
  b : 𝓞 E
  c : 𝓞 E
  d : 𝓞 E
  hn : a ≠ 0
  ha : absoluteLogHeight (a:E) ≤ (B:ℝ)^60*l
  hb : absoluteLogHeight (b:E) ≤ (B:ℝ)^60*l
  hc : absoluteLogHeight (c:E) ≤ (B:ℝ)^60*l
  hd : absoluteLogHeight (d:E) ≤ (B:ℝ)^60*l
  Z : D
  rational : letI : Algebra E D := ((algebraMap AA D).comp E.val.toRingHom).toAlgebra
             Z ∈ E⟮u,v⟯
  eqn : let X := sectionValue (planeA P) (planeQ P) v u N
        let φ := (algebraMap AA D).comp E.val.toRingHom
        Z^2 = φ a*X^3 + φ b*X^2 + φ c*X + φ d

omit [submoduleInProof_4 AA D] in
theorem Seed.ordinate (f : Seed E P u v q l) (j : E ≤ K) :
    letI : Algebra K D := ((algebraMap AA D).comp K.val.toRingHom).toAlgebra
    algebraMap AA D ((f.a:E):AA)*f.Z ∈ K⟮u,v⟯ := by
  let _ : Algebra K D := ((algebraMap AA D).comp K.val.toRingHom).toAlgebra
  let _ : Algebra E D := ((algebraMap AA D).comp E.val.toRingHom).toAlgebra
  have H (x : D) (hx : x ∈ E⟮u,v⟯) : x ∈ K⟮u,v⟯ := by
    induction hx using IntermediateField.adjoin_induction with
    | mem x h => exact subset_adjoin K _ h
    | algebraMap c => exact IntermediateField.algebraMap_mem _ (inc j c)
    | add _ _ _ _ h g => exact add_mem h g
    | mul _ _ _ _ h g => exact mul_mem h g
    | inv _ _ h => exact inv_mem h
  exact mul_mem (IntermediateField.algebraMap_mem _ (inc j (f.a:E))) (H _ f.rational)

#print axioms Seed.ordinate
end
end Buchi.S4
