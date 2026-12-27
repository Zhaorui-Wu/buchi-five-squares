import BranchPoint
import BranchProduct

open AlgebraicFunctionFields.V AlgebraicFunctionFields.V.OfSubmoduleQuotientExpEqOneTheory
open Module IntermediateField Polynomial Buchi.S4

namespace Buchi.S3.Thue

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F] {t : F}

omit [submoduleInProof_4 k F] in
private theorem shiftNe (ht : Transcendental k t) (a : k) :
    t - algebraMap k F a ≠ 0 :=
  sub_ne_zero.mpr (fun h => (transcendentalIffRange.mp ht) ⟨a,h.symm⟩)

/-- The finite zero divisor of t-a is effective of degree one. -/
private theorem shiftOne (ht : Transcendental k t) (hg : k⟮t⟯ = ⊤)
    (a : k) (P : valuationSubringInProof k F) :
    P.valuationIdentity (t - algebraMap k F a) + (natDegreeBound k t)⁻ P ≤ 1 := by
  let D := natDegreeBound k (t - algebraMap k F a) + (natDegreeBound k t)⁻
  have hn : 0 ≤ D := by
    intro Q
    change 0 ≤ natDegreeBound k (t - algebraMap k F a) Q + max (-(natDegreeBound k t Q)) 0
    rw [valuationIdentityIdentity_3, valuationIdentityIdentity_3]
    rcases lt_or_ge (Q.valuationIdentity t) 0 with h|h
    · rw [shiftPole Q h]
      omega
    · have := regularShift Q h a
      omega
  have hd : D.degree = 1 := by
    unfold D
    rw [map_add, pderivLeTotalDegree, degreeEqFinrank ht, hg, IntermediateField.finrank_top]
    norm_num
  have hle : Finsupp.single P (D P) ≤ D := by
    intro Q
    by_cases h : Q = P
    · subst Q
      rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h]
      exact hn Q
  have h := degreeNonneg (sub_nonneg.mpr hle)
  rw [map_sub, Finsupp.degree_single, hd, sub_nonneg] at h
  simpa only [D, Finsupp.add_apply, valuationIdentityIdentity_3] using h

/-- At a fixed place only the factor indexed by the residue can
contribute positively once the common pole divisor is added back. -/
private theorem shiftSum (ht : Transcendental k t) (hg : k⟮t⟯ = ⊤)
    (S : Finset k) (P : valuationSubringInProof k F) :
    ∑ a ∈ S, P.valuationIdentity (t - algebraMap k F a) ≤
      1 - (S.card : ℤ) * (natDegreeBound k t)⁻ P := by
  classical
  rw [le_sub_iff_add_le, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum (g := fun a => if P.ev t = a then (1:ℤ) else 0) ?_).trans ?_
  · intro a _
    split
    · exact shiftOne ht hg a P
    · rename_i hne
      change P.valuationIdentity (t - algebraMap k F a) + max (-(natDegreeBound k t P)) 0 ≤ 0
      rw [valuationIdentityIdentity_3]
      rcases lt_or_ge (P.valuationIdentity t) 0 with h | h
      · rw [shiftPole P h]
        omega
      · have h' : P.valuationIdentity (t - algebraMap k F a) ≤ 0 := by
          by_contra! hv
          exact hne (P.optionEquivLeftEqAeval ((P.valuationIdentityPos (shiftNe ht a)).mp hv))
        omega
  · rw [Finset.sum_ite_eq]
    split <;> norm_num

/-- Separable univariate Kummer radicands have only simple finite
zeros; all factors have the same pole divisor as the parameter. -/
theorem thueVal (ht : Transcendental k t) (hg : k⟮t⟯ = ⊤)
    {p : k[X]} (hp : p.Separable) (P : valuationSubringInProof k F) :
    P.valuationIdentity (Polynomial.aeval t p) ≤ 1 - (p.natDegree : ℤ) * (natDegreeBound k t)⁻ P := by
  let S : Finset k := ⟨p.roots,nodup_roots hp⟩
  have he : p = C p.leadingCoeff * ∏ a ∈ S, (X - C a) :=
    (IsAlgClosed.splits p).eq_prod_roots
  have hc : S.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have ha : Polynomial.aeval t p =
      algebraMap k F p.leadingCoeff * ∏ a ∈ S, (t - algebraMap k F a) := by
    conv_lhs => rw [he]
    simp only [map_mul, map_prod, map_sub, aeval_C, aeval_X]
  have hn : algebraMap k F p.leadingCoeff ≠ 0 :=
    (_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hp.ne_zero)
  rw [ha, P.orderIdentity_2 hn (Finset.prod_ne_zero_iff.mpr (fun a _ => shiftNe ht a)),
      P.algebraMapEqZero, zero_add, valProd S _ (shiftNe ht) P, ← hc]
  exact shiftSum ht hg S P

#print axioms thueVal
end Buchi.S3.Thue
