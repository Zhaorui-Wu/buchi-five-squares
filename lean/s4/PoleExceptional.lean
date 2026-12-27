import GeometricFrame
import MarkIntegralGeometry

open AlgebraicFunctionFields.V Module IntermediateField Polynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

/-- Finiteness of the exceptional set does not require a choice of
branches, nor a degree estimate, nor even the nonvanishing of Δ. -/
theorem exceptional_finite [IsAlgClosed k] [submoduleInProof_4 k F]
    (a : F) (Δ : Polynomial k) :
    {p : valuationSubringInProof k F | p.valuationIdentity a < 0 ∨
      0 < p.valuationIdentity (aeval a Δ)}.Finite := by
  apply ((natDegreeBound k a).support.finite_toSet.union
    (natDegreeBound k (aeval a Δ)).support.finite_toSet).subset
  intro p hp
  rcases hp with h|h
  · exact Or.inl (Finsupp.mem_support_iff.mpr (by rw [valuationIdentityIdentity_3]; exact h.ne))
  · exact Or.inr (Finsupp.mem_support_iff.mpr (by rw [valuationIdentityIdentity_3]; exact h.ne'))

theorem PointedPlane.exists_pole (h : PointedPlane P x z u v) :
    ∃ q : valuationSubringInProof AA D, q.valuationIdentity v < 0 :=
  exists_projection_pole h.trans_v

theorem PointedPlane.pole_degree (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) :
    ((natDegreeBound AA v)⁻).degree = (P.totalDegree : ℤ) := by
  rw [degreeEqFinrank h.trans_v,(h.power htop).2.2.1,htop]

theorem effective_card {A : Dv k F} (ha : 0 ≤ A) : (A.support.card : ℤ) ≤ A.degree := by
  rw [Finsupp.degree_apply]
  have h := Finset.sum_le_sum (s := A.support) (f := fun _ => (1:ℤ)) (g := A)
    (by
      intro i hi
      have h₁ : 0 ≤ A i := ha i
      have h₂ := Finsupp.mem_support_iff.mp hi
      omega)
  simpa using h

theorem effective_order {A : Dv k F} (ha : 0 ≤ A) (p : valuationSubringInProof k F) :
    A p ≤ A.degree := by
  have hu : Finsupp.single p (A p) ≤ A := by
    intro q
    by_cases h : q = p
    · subst q; rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h]; exact ha q
  have h := effective_card (sub_nonneg.mpr hu)
  rw [map_sub,Finsupp.degree_single] at h
  omega

theorem PointedPlane.pole_order_le (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (q : valuationSubringInProof AA D) : -q.valuationIdentity v ≤ (B:ℤ) := by
  have ht := effective_order (negPart_nonneg (natDegreeBound AA v)) q
  rw [h.pole_degree htop] at ht
  change max (-(natDegreeBound AA v q)) 0 ≤ _ at ht
  rw [valuationIdentityIdentity_3] at ht
  omega

#print axioms exceptional_finite
#print axioms PointedPlane.pole_order_le

theorem PointedPlane.pole_count_le (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B) :
    ((natDegreeBound AA v)⁻).support.card ≤ B := by
  have ht := effective_card (negPart_nonneg (natDegreeBound AA v))
  rw [h.pole_degree htop] at ht
  omega

/-- Clearing the expected poles of Δ(a) yields an effective divisor. -/
theorem effective_eval [IsAlgClosed k] [submoduleInProof_4 k F]
    {a : F} (ht : Transcendental k a) (Δ : Polynomial k) (hΔ : Δ ≠ 0) :
    0 ≤ natDegreeBound k (aeval a Δ) + Δ.natDegree • (natDegreeBound k a)⁻ := by
  have ha : a ∈ pImpl (natDegreeBound k a)⁻ := by
    apply (valuationIdentityIff_3 ht.ne_zero).mpr
    intro p
    change -max (-(natDegreeBound k a p)) 0 ≤ _
    rw [valuationIdentityIdentity_3]
    omega
  have hz : aeval a Δ ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr hΔ
  apply (addIff_4 hz).mp
  rw [aeval_eq_sum_range]
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  exact withZeroExpLeExpLe (nsmul_le_nsmul_left (negPart_nonneg _)
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (powMembership_31 ha j)

#print axioms effective_eval

/-- The finite-fibre ramification order is bounded by the same degree
as the pole order, even before choosing a local parameter. -/
theorem PointedPlane.fiber_order_le (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (q : valuationSubringInProof AA D) (α : AA) :
    q.valuationIdentity (v - algebraMap AA D α) ≤ (B:ℤ) := by
  have he := effective_eval h.trans_v (X - Polynomial.C α) (X_sub_C_ne_zero α)
  rw [map_sub,aeval_X,aeval_C,natDegree_X_sub_C,one_smul] at he
  have ht := effective_order he q
  rw [Finsupp.add_apply,valuationIdentityIdentity_3,map_add,pderivLeTotalDegree,
    h.pole_degree htop] at ht
  have hu : 0 ≤ (natDegreeBound AA v)⁻ q := negPart_nonneg (natDegreeBound AA v) q
  omega

theorem PointedPlane.exceptional_count_le (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (Δ : Polynomial AA) (hΔ : Δ ≠ 0) :
    {p : valuationSubringInProof AA D | p.valuationIdentity v < 0 ∨
      0 < p.valuationIdentity (aeval v Δ)}.ncard ≤ (Δ.natDegree + 1) * B := by
  let A := (natDegreeBound AA v)⁻
  let Z := natDegreeBound AA (aeval v Δ) + Δ.natDegree • A
  have hA : 0 ≤ A := negPart_nonneg _
  have hZ : 0 ≤ Z := effective_eval h.trans_v Δ hΔ
  have hcount := effective_card (add_nonneg hZ hA)
  have hdeg : (Z+A).degree = ((Δ.natDegree + 1) * P.totalDegree : ℕ) := by
    unfold Z A
    rw [map_add,map_add,pderivLeTotalDegree,zero_add,map_nsmul,nsmul_eq_mul,
      h.pole_degree htop,Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  rw [hdeg] at hcount
  refine le_trans (b := ((↑(Z+A).support : Set (valuationSubringInProof AA D)).ncard)) ?_ ?_
  · apply Set.ncard_le_ncard _ (Z+A).support.finite_toSet
    intro p hp
    apply Finsupp.mem_support_iff.mpr
    rw [Finsupp.add_apply]
    apply ne_of_gt
    rcases hp with hp|hp
    · apply add_pos_of_nonneg_of_pos (hZ p)
      change 0 < max (-(natDegreeBound AA v p)) 0
      rw [valuationIdentityIdentity_3]
      omega
    · refine add_pos_of_pos_of_nonneg ?_ (hA p)
      unfold Z
      rw [Finsupp.add_apply,valuationIdentityIdentity_3]
      exact add_pos_of_pos_of_nonneg hp ((nsmul_nonneg hA Δ.natDegree) p)
  · rw [Set.ncard_coe_finset]
    exact (Int.ofNat_le.mp hcount).trans (Nat.mul_le_mul_left _ hd)

#print axioms PointedPlane.fiber_order_le
#print axioms PointedPlane.exceptional_count_le
end Buchi.S4
