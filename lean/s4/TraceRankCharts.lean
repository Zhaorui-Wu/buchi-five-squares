import MarkIntegral
import SpecializeRoot

open AlgebraicFunctionFields.V IntermediateField Polynomial
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {k F : Type} [Field k] [Field F] [Algebra k F] {a x : F} {n : ℕ}

/-- Integrality relative to the specified coordinate, without committing
to one of the two polynomial algebra instances on the function field. -/
def IntegralAt (k : Type) [Field k] [Algebra k F] (a x : F) : Prop :=
  ∀ _ : Algebra (Polynomial k) F, (∀ p, algebraMap (Polynomial k) F p = aeval a p) →
    IsIntegral (Polynomial k) x

theorem IntegralAt.mul {y : F} (hx : IntegralAt k a x) (hy : IntegralAt k a y) :
    IntegralAt k a (x*y) := fun _ he => (hx _ he).mul (hy _ he)

theorem IntegralAt.pow (hx : IntegralAt k a x) (i : ℕ) :
    IntegralAt k a (x^i) := fun _ he => (hx _ he).pow i

theorem integralAt_plane (p : Fin n → Polynomial k)
    (h : x^n + ∑ i : Fin n, aeval a (p i) * x^i.val = 0) : IntegralAt k a x := by
  intro _ he
  refine ⟨_,monic_X_pow_add (degree_sum_fin_lt p),?_⟩
  rw [← aeval_def]
  simp only [map_add,map_pow,aeval_X,map_sum,map_mul,aeval_C,he]
  exact h

theorem reverse_eval (ha : a ≠ 0) (p : Polynomial k) (hn : p.natDegree ≤ n) :
    aeval a⁻¹ (reflect n p) = a⁻¹ ^ n * aeval a p := by
  let : Invertible a := invertibleOfNonzero ha
  have he := eval₂_reflect_mul_pow (algebraMap k F) a n p hn
  rw [invOf_eq_inv] at he
  rw [aeval_def,aeval_def,← he,mul_left_comm,← mul_pow,inv_mul_cancel₀ ha,one_pow,mul_one]

theorem integralAt_reverse (p : Fin n → Polynomial k) (ha : a ≠ 0)
    (hd : ∀ i, (p i).natDegree ≤ n-i.val)
    (h : x^n + ∑ i : Fin n, aeval a (p i) * x^i.val = 0) :
    IntegralAt k a⁻¹ (a⁻¹*x) := by
  apply integralAt_plane (fun i => reflect (n-i.val) (p i))
  rw [mul_pow]
  convert congrArg (fun z => a⁻¹ ^ n * z) h using 1
  · rw [mul_add,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [reverse_eval ha _ (hd i),mul_pow,mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel i.isLt.le]
  · exact (mul_zero _).symm

#print axioms integralAt_reverse
end Buchi.S4.Window.NF.RR
