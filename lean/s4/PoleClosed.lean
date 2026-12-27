import PoleShift
import PhysicalOmega

open Buchi.S3 IntermediateField AlgebraicFunctionFields.V Module
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open Buchi.S4.Window Buchi.S4.Window.NF Buchi.S4.Window.NF.RR
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D} {l : ℝ} {m : ℕ}
  {E : IntermediateField ℚ AA} [NumberField E]
  {K I : Type} [Field K] [NumberField K] [Algebra E K] [IsGalois E K] [Fintype I]
  {q : valuationSubringInProof AA D}


omit [Fintype I] [NumberField E] [NumberField K] [IsGalois E K] in
theorem orbit_closed (b : I → Row K) :
    Closed E (fun i : I × (K ≃ₐ[E] K) => (b i.1).conj i.2) := by
  intro σ i
  refine ⟨(i.1,i.2.trans σ.symm),?_⟩
  simp [Row.conj,Option.map_map, Function.comp_def]
  ext t
  simp [PowerSeries.coeff_map]

#print axioms orbit_closed

end
end Buchi.S4
