import ParamRepresentatives
import ParamRecovered
import ParamChartPair

open MvPolynomial IntermediateField Module AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S4 Buchi.S4.Window Buchi.S4.Window.NF Buchi.S2
namespace Buchi.S3.Param
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D} {d : ℕ} {l : ℝ}
  {I : Type} [Fintype I]

variable [Algebra ℚ D] [IsScalarTower ℚ AA D] {t : D}

theorem coordinates_of_representatives (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree) (hp : P.totalDegree ≤ B) (hL : 1 + coeffLogSup P ≤ l)
    (htr : Transcendental AA t) (hgen : AA⟮t⟯ = ⊤)
    (hu : u ∈ ℚ⟮t⟯) (hv : v ∈ ℚ⟮t⟯)
    (du : finrank AA⟮u⟯ D ≤ B) (dv : finrank AA⟮v⟯ D ≤ B)
    (data : Representatives u v t l) : ShortParam u v l := by
  obtain ⟨R,S,dR,dS,mR,mS,hS,htr',hgen',p,q,hpq,he⟩ :=
    parameter_of_representatives h ht hp hL htr data
  let r := aeval ![u,v] R / aeval ![u,v] S
  have hr : ℚ⟮r⟯ = ℚ⟮t⟯ := by
    rw [show r = _ from he]
    exact (hpq.generator (htr.of_tower_top ℚ)).2
  have ht' : AA⟮r⟯ = ⊤ := hgen'.trans hgen
  rw [← hr] at hu hv
  exact ⟨r,htr',ht',Or.inl
    ⟨recovered h ht hp hL R S dR dS mR mS hS 0 htr' ht' hu h.trans du,
     recovered h ht hp hL R S dR dS mR mS hS 1 htr' ht' hv h.trans_v dv⟩⟩

#print axioms coordinates_of_representatives
end
end Buchi.S3.Param
