import ParamRational
import ParamIntegralPair
import ParamPrimitiveReturn
import ParamPrimitiveRank

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Buchi.S3.Param

theorem PointedPlane.graph (h : PointedPlane P x z u v) (hg : genusImpl AA D = 0) :
    ∃ (e : D →ₐ[AA] LaurentSeries AA) (r : D) (A : Fractions),
      PhysicalChart x z u v e ∧ AA⟮r⟯ = ⊤ ∧ (e r).order = -1 ∧ Graph A P 1 1 r ![u,v] := by
  obtain ⟨e,r,he,ht,hr,ho,⟨p,q,hq,ha,_⟩,⟨m,n,hn,hb,_⟩⟩ := h.rationalChart hg
  obtain ⟨a,b,hb',hu⟩ := integral_pair hr hq ha
  obtain ⟨c,d,hd',hv⟩ := integral_pair hr hn hb
  refine ⟨e,r,⟨a,b,c,d⟩,he,ht,ho,hr,h.trans,plane_map_zero h.generic,hb',hd',?_,?_⟩
  · simpa using hu
  · simpa using hv

#print axioms PointedPlane.graph
end
end Buchi.S4
