import ParamPoleMember
import ParamPoleSpace

open Buchi.S3 IntermediateField AlgebraicFunctionFields.V Module
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open Buchi.S4.Window Buchi.S4.Window.NF Buchi.S4.Window.NF.RR
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D} {l : ℝ} {m : ℕ}
  {E : IntermediateField ℚ AA}
  {K I : Type} [Field K] [Algebra E K] [Fintype I]
  {q : valuationSubringInProof AA D}
open scoped Classical

open Polynomial
namespace Window.NF.RR
variable {n : ℕ} [Algebra ℚ D] [IsScalarTower ℚ AA D] {t : D}

omit [submoduleInProof_4 AA D] [IsScalarTower ℚ AA D] in
theorem polePoly_rat (A : ℤ) (W : Col n → ℤ) (hu : u ∈ ℚ⟮t⟯) (hv : v ∈ ℚ⟮t⟯) :
    MvPolynomial.aeval ![u,v] (polePoly A W) ∈ ℚ⟮t⟯ := by
  rw [polePoly,map_sum]
  apply sum_mem
  intro i _
  simp only [map_mul,map_pow,map_intCast,MvPolynomial.aeval_X,
    Matrix.cons_val_zero,Matrix.cons_val_one,eq_intCast]
  exact mul_mem (mul_mem (intCast_mem _ _) (pow_mem hv _))
    (pow_mem (mul_mem (intCast_mem _ _) hu) _)

omit [submoduleInProof_4 AA D] in
theorem poleDelta_rat (p : Polynomial (↥(⊥ : IntermediateField ℚ AA))) (hv : v ∈ ℚ⟮t⟯) :
    aeval v (p.map (⊥ : IntermediateField ℚ AA).val.toRingHom) ∈ ℚ⟮t⟯ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add,map_add]; exact add_mem hp hq
  | monomial m a =>
    obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp a.property
    rw [Polynomial.map_monomial,← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
    change algebraMap AA D a.val * v^m ∈ ℚ⟮t⟯
    rw [← hc,← IsScalarTower.algebraMap_apply ℚ AA D]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem hv _)

end Window.NF.RR

variable [Algebra ℚ D] [IsScalarTower ℚ AA D] {t : D}

omit [Fintype I] in
theorem PointedPlane.rationalPoleSections (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree)
    (htr : Transcendental AA t) (htop : AA⟮t⟯ = ⊤) (hu : u ∈ ℚ⟮t⟯) (hv : v ∈ ℚ⟮t⟯)
    [Algebra (↥(⊥ : IntermediateField ℚ AA)) K]
    (b : I → Row K) (φ : K →ₐ[(↥(⊥ : IntermediateField ℚ AA))] AA)
    (hb : CompleteRows (E := ⊥) P u v φ b) :
    ∃ c : D, c ≠ 0 ∧ ∀ W : Col (P.degreeOf 0) → ℤ,
      (system (P.degreeOf 0) (4*B^2+8) (below b)).mulVec (fun j => (W j : K)) = 0 →
      ∃ p : Polynomial ℚ, p.natDegree ≤ P.degreeOf 0 ∧
        MvPolynomial.aeval ![u,v] (polePoly (planeA P) W) = aeval t p / c := by
  obtain ⟨c,hc,hp⟩ := h.poleSpace ht htr htop hv
  obtain ⟨_,hn,_,w,hw⟩ := h.power ht
  have : FiniteDimensional AA⟮v⟯ D := Module.Finite.of_basis w
  obtain ⟨_,_,_,_,hev⟩ := algebraMapEqAeval_3 h.trans_v
  have hy := planeEquation P u v ht h.generic
  have hy' := monicPoles _ (scaledDegrees (A := planeA P) _ (planeQ_degree P ht))
    (scaledRelation _ hn hy)
  let δ := aeval v ((polarDet P ⊥).map (⊥ : IntermediateField ℚ AA).val.toRingHom)
  have hδ : δ ≠ 0 := gramEvalNe (E := ⊥) (planeQ P) hn w hw hev hy
  refine ⟨c/δ,div_ne_zero hc hδ,fun W hW => ?_⟩
  obtain ⟨p,hd,he⟩ := hp _ (polePoly_mem b φ hb hy' hδ W hW)
    (div_mem (polePoly_rat _ _ hu hv) (poleDelta_rat _ hv))
  refine ⟨p,hd,?_⟩
  rw [(div_eq_iff hδ).mp he,div_div_eq_mul_div,div_mul_eq_mul_div]

#print axioms PointedPlane.rationalPoleSections
end
end Buchi.S4
