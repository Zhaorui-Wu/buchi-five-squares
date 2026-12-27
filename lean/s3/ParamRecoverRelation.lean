import Mathlib

/-! Rational null vector supplied by any bounded-degree coordinate presentation. -/
namespace Buchi.S3.Param

open Polynomial

variable {E : Type*} [Field E] [Algebra ℚ E] {t b : E} {B : ℕ} {p q : ℚ[X]}

/-- The true block carries q and the false block carries -p. -/
theorem recoverRelation (hp : p.natDegree ≤ B) (hq : q.natDegree ≤ B)
    (hn : q ≠ 0) (he : b * aeval t q = aeval t p) :
    ∃ c : Bool × Fin (B+1) → ℚ, c ≠ 0 ∧
      ∑ i : Bool × Fin (B+1), c i • ((if i.1 then b else 1) * t^i.2.val) = 0 := by
  let c := fun i : Bool × Fin (B+1) =>
    if i.1 then q.coeff i.2.val else -p.coeff i.2.val
  refine ⟨c, ?_, ?_⟩
  · intro hc
    exact leadingCoeff_ne_zero.mpr hn
      (congrFun hc (true, ⟨q.natDegree, Nat.lt_succ_of_le hq⟩))
  · have ev (P : ℚ[X]) (hP : P.natDegree ≤ B) :
        aeval t P = ∑ i : Fin (B+1), P.coeff i.val • t^i.val := by
      rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hP)]
      exact (Fin.sum_univ_eq_sum_range (fun i => P.coeff i • t^i) _).symm
    rw [ev p hp, ev q hq, Finset.mul_sum] at he
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [c, Bool.false_eq_true, ↓reduceIte, one_mul, neg_smul, Finset.sum_neg_distrib,
      ← mul_smul_comm]
    exact add_neg_eq_zero.mpr he

#print axioms recoverRelation

end Buchi.S3.Param
