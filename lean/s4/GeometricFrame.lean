import GeometricModel
import PlaneFrameSmooth
import PlaneFrameMass
import PlanePower

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

theorem PointedPlane.trans_v (h : PointedPlane P x z u v) :
    Transcendental AA v := by
  obtain ⟨ι,s,hι,_,_,hv⟩ := h.expansion
  apply transcendentalIffRange.mpr
  rintro ⟨c,hc⟩
  apply markParameter z c
  rw [← hv,← hc,hι,LaurentSeries.algebraMap_apply]

theorem PointedPlane.gen_v (h : PointedPlane P x z u v) :
    AA⟮v,u⟯ = ⊤ := by
  rw [Set.pair_comm]
  exact h.gen

theorem PointedPlane.reframe (h : PointedPlane P x z u v) :
    ∃ t : ℕ, t ≤ P.totalDegree+1 ∧
      (planeFrame t P).degreeOf 0 = P.totalDegree ∧
      (planeFrame t P).totalDegree = P.totalDegree ∧
      PointedPlane (planeFrame t P) x (z+(t:ℤ)*x) u (v+(t:D)*u) := by
  have hp : P ≠ 0 := fun he => h.irreducible.ne_zero (by rw [he,map_zero])
  obtain ⟨t,ht,hs,hd,hd'⟩ := planeFrame_smooth P hp x z (Or.inl h.smooth)
  refine ⟨t,ht,hd,hd',planeFrame_irreducible t P h.irreducible,
    (planeFrame_eval t P x z).trans h.physical,hs,
    (planeFrame_aeval t P u v).trans h.generic,?_,h.trans,h.genus⟩
  let K := AA⟮u,v+(t:D)*u⟯
  have hu : u ∈ K := subset_adjoin AA _ (by simp)
  have hw : v+(t:D)*u ∈ K := subset_adjoin AA _ (by simp)
  have hv := K.sub_mem hw (K.mul_mem (K.natCast_mem t) hu)
  rw [add_sub_cancel_right] at hv
  apply top_unique
  rw [← h.gen]
  apply adjoin_le_iff.mpr
  rintro d (rfl|hd)
  · exact hu
  · rw [Set.mem_singleton_iff.mp hd]; exact hv

theorem PointedPlane.power (h : PointedPlane P x z u v) (hd : P.degreeOf 0 = P.totalDegree) :
    NF.planeA P ≠ 0 ∧ 0 < P.degreeOf 0 ∧ Module.finrank AA⟮v⟯ D = P.degreeOf 0 ∧
      ∃ b : Module.Basis (Fin (P.degreeOf 0)) AA⟮v⟯ D,
        ∀ i, b i = ((NF.planeA P:D)*u)^i.val :=
  NF.planePower P u v h.irreducible h.generic hd h.gen_v h.trans_v

#print axioms PointedPlane.reframe
#print axioms PointedPlane.power
end
end Buchi.S4
