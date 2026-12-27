import ParamRelationAction
import ParamRelationLinear
import PoleBranches

open MvPolynomial IntermediateField Module AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S4 Buchi.S4.Window Buchi.S4.Window.NF Buchi.S2
namespace Buchi.S3.Param
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D} {d : ℕ} {l : ℝ}
  {I : Type} [Fintype I]

def relTable (P : Plane) (d : ℕ) (R : I → Plane) :
    Matrix (Fin (P.degreeOf 0) × Fin (P.degreeOf 0) × ℕ) I ℤ :=
  Matrix.of fun j i => (relationMatrix (planeA P) (planeQ P) d (R i) j.1 j.2.1).coeff j.2.2

theorem relTable_aa (h : PointedPlane P x z u v) (ht : P.degreeOf 0 = P.totalDegree)
    (R : I → Plane) (hd : ∀ i, (R i).totalDegree ≤ d) (c : I → AA) :
    0 = ∑ i, c i • aeval ![u,v] (R i) ↔
    ∀ j k t, 0 = ∑ i, c i * ((relTable P d R (j,k,t) i):AA) := by
  obtain ⟨ha,hn,_,w,hw⟩ := h.power ht
  have : FiniteDimensional AA⟮v⟯ D := Module.Finite.of_basis w
  obtain ⟨_,_,_,_,hev⟩ := algebraMapEqAeval_3 h.trans_v
  have hy := planeEquation P u v ht h.generic
  have hφ (p : Polynomial ℤ) : algebraMap AA⟮v⟯ D (intBase AA⟮v⟯ p) = Polynomial.aeval v p := by
    rw [intBase,RingHom.comp_apply,← IsScalarTower.algebraMap_apply,hev]
    exact Polynomial.aeval_map_algebraMap AA v p
  let : CharZero D := charZero_of_injective_algebraMap (algebraMap AA D).injective
  have hn' : (planeA P : D)^d ≠ 0 := pow_ne_zero _ (by exact_mod_cast ha)
  simpa only [Matrix.zero_apply,Polynomial.coeff_zero, Int.cast_zero,relTable,Matrix.of_apply] using
    relation_linear (Y := 0) (X := fun i => aeval ![u,v] (R i)) hn w hev 0
      (fun i => relationMatrix (planeA P) (planeQ P) d (R i)) hn' (by simp)
      (fun i => relationMatrix_action (planeQ P) hn w hw _ hφ hy (R i) (hd i)) c

#print axioms relTable_aa
end
end Buchi.S3.Param
