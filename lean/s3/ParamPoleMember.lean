import ParamPoleRows
import TraceRankSpace
import TraceRankConstants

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
variable {n : ℕ}

def polePoly (A : ℤ) (W : Col n → ℤ) : Plane :=
  ∑ c : Col n, MvPolynomial.C (W c) * MvPolynomial.X 1 ^ c.2.val *
    (MvPolynomial.C A * MvPolynomial.X 0) ^ c.1.val

omit [submoduleInProof_4 AA D] in
theorem polePoly_eval (A : ℤ) (W : Col n → ℤ) (u v : D) :
    MvPolynomial.aeval ![u,v] (polePoly A W) =
      sectionMap AA n (4*B^2+8) v ((A:D)*u) 1 (fun c => (W c : AA)) := by
  rw [polePoly,map_sum,sectionMap,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [LinearMap.smulRight_apply,Algebra.smul_def,mul_assoc]

theorem polePack_degree (U : Fin n × Fin (m+1) → AA) (i : Fin n) :
    (pack U i).natDegree ≤ m := by
  unfold pack
  apply natDegree_sum_le_of_forall_le
  exact fun j _ => (natDegree_C_mul_X_pow_le ..).trans (Nat.le_of_lt_succ j.isLt)

theorem vector_pack (U : Fin n × Fin (m+1) → AA) : vectorOf m (pack U) = U := by
  funext ⟨i,j⟩
  exact pack_coeff U i j

omit [submoduleInProof_4 AA D] in
theorem polePack_eval (a y : D) (U : Fin n × Fin (m+1) → AA) :
    sectionMap AA n m a y 1 U = ∑ i, aeval a (pack U i) * y^i.val := by
  simpa only [vector_pack,div_one] using
    sectionMap_apply _ a y 1 (polePack_degree U)

theorem polePack_injective (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree) :
    Function.Injective (sectionMap AA (P.degreeOf 0) m v ((planeA P:D)*u) 1) := by
  obtain ⟨_,_,_,w,hw⟩ := h.power ht
  intro U V he
  rw [polePack_eval,polePack_eval] at he
  have hpack : pack U = pack V := funext (power_unique h.trans_v w hw (pack U) (pack V) he)
  rw [← vector_pack U,← vector_pack V,hpack]

theorem polePoly_independent [Algebra ℚ D] [IsScalarTower ℚ AA D]
    (h : PointedPlane P x z u v) (ht : P.degreeOf 0 = P.totalDegree)
    {W : I → Col (P.degreeOf 0) → ℤ}
    (hW : LinearIndependent ℚ (fun i j => (W i j : ℚ))) :
    LinearIndependent ℚ (fun i => MvPolynomial.aeval ![u,v] (polePoly (planeA P) (W i))) := by
  rw [Fintype.linearIndependent_iff] at hW ⊢
  intro c hc
  apply hW
  let L := (sectionMap AA (P.degreeOf 0) (4*B^2+8) v ((planeA P:D)*u) 1).restrictScalars ℚ
  have hu : ∑ i, c i • (fun j => (W i j:AA)) = 0 := by
    apply (show Function.Injective L from polePack_injective h ht)
    rw [map_sum,map_zero]
    simp_rw [map_smul]
    simp_rw [polePoly_eval] at hc
    exact hc
  funext j
  apply (algebraMap ℚ AA).injective
  simpa [Finset.sum_apply,Algebra.smul_def] using congrFun hu j

#print axioms polePoly_independent

omit [Fintype I] in
theorem polePoly_mem
    (b : I → Row K) (φ : K →ₐ[E] AA)
    (hb : CompleteRows P u v φ b)
    (hy : (planeA P:D)*u ∈ pImpl (natDegreeBound AA v)⁻)
    (hδ : aeval v ((polarDet P E).map E.val.toRingHom) ≠ 0)
    (W : Col (P.degreeOf 0) → ℤ)
    (hW : (system (P.degreeOf 0) (4*B^2+8) (below b)).mulVec (fun j => (W j : K)) = 0) :
    MvPolynomial.aeval ![u,v] (polePoly (planeA P) W) /
      aeval v ((polarDet P E).map E.val.toRingHom) ∈ pImpl (natDegreeBound AA v)⁻ := by
  let U := fun c => (W c : AA)
  let N := pack U
  let δ := aeval v ((polarDet P E).map E.val.toRingHom)
  let f := MvPolynomial.aeval ![u,v] (polePoly (planeA P) W) / δ
  have hEq : δ*f = ∑ i, aeval v (N i) * ((planeA P:D)*u)^i.val := by
    unfold f
    rw [mul_div_cancel₀ _ hδ,polePoly_eval,polePack_eval]
  change f ∈ _
  by_cases hf : f = 0
  · rw [hf]; exact Submodule.zero_mem _
  apply poleOrderIff.mpr
  intro p
  by_cases hbad : p.valuationIdentity v < 0 ∨ 0 < p.valuationIdentity δ
  · obtain ⟨i,hi⟩ := hb.2 p hbad
    have hd : ∀ i, PowerSeries.X ^ (b i).order ∣
        ((b i).extend φ.toRingHom).jetEval (4*B^2+8) N := by
      apply (below_extend_ker b φ.toRingHom N).mp
      have hvec : vectorOf (4*B^2+8) N = φ.toRingHom ∘ (fun j => (W j:K)) := by
        change vectorOf _ (pack U) = _
        rw [vector_pack]
        funext j
        exact (map_intCast φ.toRingHom (W j)).symm
      rw [hvec]
      funext j
      rw [← RingHom.map_mulVec,hW,Pi.zero_apply,map_zero,Pi.zero_apply]
    have hp := Row.RealizedAt.bound hi (hb.1 i).1 hf hδ N (polePack_degree U) hEq (hd i)
    rw [Finsupp.single_eq_same] at hp
    unfold poleAllowance at hp
    omega
  push Not at hbad
  have hy' := poleOrderIff.mp hy p
  rw [min_eq_right hbad.1] at hy' ⊢
  exact ordinary_regular hbad.1 hy' hf hδ hbad.2 N hEq

#print axioms polePoly_mem
end Window.NF.RR
end
end Buchi.S4
