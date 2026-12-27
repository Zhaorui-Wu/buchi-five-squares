import FirstPlane
import BridgeCurve

open Polynomial
namespace Buchi.S9
noncomputable section

/-- Insert a polynomial in x,v into the two slot vectors with v = y^(p^21). -/
def planeLift (k : Type) [Field k] (p : ℕ) : k[X][X] →+* PairSlots k 21 :=
  MvPolynomial.C.comp ((expand (Slots k 21) (p^21)).toRingHom.comp
    (mapRingHom MvPolynomial.C))

/-- After applying curveStar, both coordinates carry the same degree cost. -/
theorem planeLift_degree {k : Type} [Field k] (p : ℕ) (V : k[X][X]) (d : ℕ)
    (hV : ∀ i ∈ V.support, (V.coeff i).natDegree + i ≤ d) :
    (pairScale k 21 p (planeLift k p (curveStar (p^21) V))).natDegree ≤ d * p^21 := by
  change (pairScale k 21 p (MvPolynomial.C (expand _ (p^21)
    ((curveStar (p^21) V).map MvPolynomial.C)))).natDegree ≤ _
  rw [← map_expand, curveStar, V.as_sum_support_C_mul_X_pow, Polynomial.map_sum,
    map_sum, Polynomial.map_sum, map_sum, map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, map_mul, expand_C,
    map_pow, expand_X, ← pow_mul, mul_comm (p^21) i]
  apply plane_degree
  intro j hj
  rw [mem_support_iff, coeff_C_mul_X_pow] at hj
  rw [coeff_C_mul_X_pow]
  split
  · subst j
    change (expand k (p^21) _).natDegree + _ ≤ _
    rw [natDegree_expand, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (hV i hi)
  · simp_all

theorem restore_budget {R P e d b : ℕ} (hR : 2 ≤ R) (he : e ≤ R^24 * P)
    (hd : d ≤ R^24 * P) (hb : b ≤ R) : e + b * d ≤ R^26 * P := by
  calc
    e + b * d ≤ R^24 * P + R * (R^24 * P) := Nat.add_le_add he (Nat.mul_le_mul hb hd)
    _ = (1 + R) * (R^24 * P) := by rw [add_mul, one_mul]
    _ ≤ R^2 * (R^24 * P) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = R^26 * P := by rw [← mul_assoc, ← pow_add]

#print axioms planeLift_degree
#print axioms restore_budget
end
end Buchi.S9
