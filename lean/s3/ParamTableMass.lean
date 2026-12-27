import ParamTableAA
import ParamRelationMass

open MvPolynomial IntermediateField Module AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S4 Buchi.S4.Window Buchi.S4.Window.NF Buchi.S2
namespace Buchi.S3.Param
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D} {d : ℕ} {l : ℝ}
  {I : Type} [Fintype I]

omit [Fintype I] in
theorem relTable_mass {e : ℕ} (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree) (hp : P.totalDegree ≤ B) (hL : 1 + coeffLogSup P ≤ l)
    (R : I → Plane) (hd : ∀ i, (R i).totalDegree ≤ d) (hd' : d ≤ B^5) (he : 19 ≤ e)
    (hm : ∀ i, coeffMass (R i) ≤ Real.exp (2*(B:ℝ)^e*l)) :
    ∀ j i, |(relTable P d R j i:ℝ)| ≤ Real.exp ((B:ℝ)^(e+1)*l) := by
  obtain ⟨_,hn,_⟩ := h.power ht
  obtain ⟨hl,hA,hq⟩ := planeHeight P hL
  have hn' := ht.trans_le hp
  rintro ⟨j,k,t⟩ i
  exact relationMatrix_mass (planeA P) (planeQ P) (R i) (by decide) hn hn' hl hA
    (fun r => (planeQ_degree P ht r).trans ((Nat.sub_le _ _).trans hn'))
    hq (hd i) hd' he (hm i) j k t

#print axioms relTable_mass
end
end Buchi.S3.Param
