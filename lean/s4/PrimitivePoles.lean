import PrimitiveSources
import BranchFamily
import BranchPoint
open AlgebraicFunctionFields.V Module IntermediateField
namespace Buchi.S4

variable {k F E : Type} [Field k] [IsAlgClosed k]
  [Field F] [Algebra k F] [submoduleInProof_4 k F]
  [Field E] [Algebra k E] [submoduleInProof_4 k E]
  [Algebra F E] [IsScalarTower k F E]

theorem poleOrderIff {x y : F} : y ∈ pImpl (natDegreeBound k x)⁻ ↔
    ∀ P : valuationSubringInProof k F,
      min (P.valuationIdentity x) 0 ≤ P.valuationIdentity y := by
  by_cases hy : y = 0
  · simp [hy,valuationSubringInProof.valuationIdentity]
  rw [valuationIdentityIff_3 hy]
  apply forall_congr'
  intro P
  rw [negPart_def,Finsupp.sup_apply,Finsupp.neg_apply,Finsupp.zero_apply,
    valuationIdentityIdentity_3]
  omega

theorem polePull {x y : F} (h : y ∈ pImpl (natDegreeBound k x)⁻) :
    algebraMap F E y ∈ pImpl (natDegreeBound k (algebraMap F E x))⁻ := by
  let m := inclusion k F E
  change m.φ y ∈ pImpl (natDegreeBound k (m.φ x))⁻
  apply poleOrderIff.mpr
  intro Q
  rw [m.valuationIdentityEqComapDistinct,m.valuationIdentityEqComapDistinct]
  have he := (m.valuePos Q).le
  simpa only [mul_min_of_nonneg _ _ he, mul_zero] using
    mul_le_mul_of_nonneg_left (poleOrderIff.mp h (m.finrankBound Q)) he

theorem rootPole {x y : F} (h : y ^ 2 ∈ pImpl (natDegreeBound k x)⁻) :
    y ∈ pImpl (natDegreeBound k x)⁻ := by
  by_cases hy : y = 0
  · simp [hy]
  apply poleOrderIff.mpr
  intro P
  have hp := poleOrderIff.mp h P
  rw [pow_two,P.orderIdentity_2 hy hy] at hp
  omega

theorem firstPoleOrder (D : Mark k F) {v : E} (hv : v ^ 2 = algebraMap F E D.first)
    {a : F} (ha : D.q.valuationIdentity a < 0)
    (Q : valuationSubringInProof k E) :
    min (Q.valuationIdentity (algebraMap F E a)) 0 ≤ Q.valuationIdentity v ∧
    ((inclusion k F E).finrankBound Q ≠ D.q → 0 ≤ Q.valuationIdentity v) := by
  let m := inclusion k F E
  have hn : v ≠ 0 := fun h => ((map_ne_zero (algebraMap F E)).mpr D.first_ne)
    (by rw [← hv,h]; simp)
  have he := m.valuePos Q
  have hval : Q.valuationIdentity v + Q.valuationIdentity v =
      m.e Q * (m.finrankBound Q).valuationIdentity D.x := by
    rw [← Q.orderIdentity_2 hn hn, ← pow_two,hv]
    change Q.valuationIdentity (m.φ D.first) = _
    rw [m.valuationIdentityEqComapDistinct,D.valFirst]
  by_cases hp : m.finrankBound Q = D.q
  · change min (Q.valuationIdentity (m.φ a)) 0 ≤ _ ∧ (m.finrankBound Q ≠ D.q → _)
    rw [m.valuationIdentityEqComapDistinct,hp]
    rw [hp,D.pole] at hval
    have hle := mul_le_mul_of_nonneg_left (show D.q.valuationIdentity a ≤ -1 by omega) he.le
    constructor
    · omega
    · exact fun h => False.elim (h rfl)
  · have h := mul_nonneg he.le (D.regular _ hp)
    constructor <;> intros <;> omega

#print axioms firstPoleOrder
end Buchi.S4
