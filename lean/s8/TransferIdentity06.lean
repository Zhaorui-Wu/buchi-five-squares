import ShiftedInput06

open MvPolynomial WittVector
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace Arithmetic.WittCoordinateVanishing.Buchi06
noncomputable section

variable {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CommRing S] [CharP S p]

/-- Cancellation requires only the inverse of the zeroth coordinate.
    The length-22 equality restricts to every slot used by the input. -/
theorem displacement_cleared (z : WittVector p S) (x : Pt p (Fin 2) S)
    (U : Pt p (Fin 3) S) (u : S) (hu : (z + U 2).coeff 0 * u = 1) (v : XY) :
    slotNumer (z + U 2) (U v.1.1.castSucc - U 2 * x v.1.1) v.1.2 =
      (z + U 2).coeff 0 ^ clearing p v * (displacement z x U u v.1.1).coeff v.1.2 := by
  let w := U v.1.1.castSucc - U 2 * x v.1.1
  have h : truncate 22 w = truncate 22 ((z + U 2) * displacement z x U u v.1.1) := by
    unfold displacement
    rw [← mul_assoc, map_mul _ (_ * reciprocal22 _ _), reciprocal22_cancel _ _ hu, one_mul]
  have h' : truncate (v.1.2+1) w =
      truncate (v.1.2+1) ((z + U 2) * displacement z x U u v.1.1) := by
    apply TruncatedWittVector.ext
    intro j
    have hj : j.val < 22 := lt_of_lt_of_le j.isLt v.2
    exact congrArg (fun y => y.coeff ⟨j.val,hj⟩) h
  exact (slotNumer_congr _ rfl h').trans (slotNumer_cancel _ _ _)

variable [Algebra K S]

/-- §8.3. Transfer the homogeneous derivatives to the original affine
    derivatives with polynomial multipliers. The inverse u has disappeared
    from every term, and the remaining exponents are nonnegative. -/
theorem transfer_identity (z : WittVector p S) (x : Pt p (Fin 2) S)
    (U : Pt p (Fin 3) S) (u : S) (hu : (z + U 2).coeff 0 * u = 1)
    (N : ℕ) (f : MvPolynomial XY K) (hf : ExpCardCondition (clearing p) f N)
    (hI : ∀ I ∈ (isRelPrimeBind p (depInProof 2 22) K f).support,
      Finsupp.weight (clearing p) I ≤ N) :
    let F := homInput p N f
    (∑ J ∈ (isRelPrimeBind p (depInProof 3 22) K F).support,
      ev K (depInProof 3 22) (chart z x) (D p K J F) *
      ev K (depInProof 3 22) U (monomial J 1)) =
    ∑ I ∈ (isRelPrimeBind p (depInProof 2 22) K f).support,
      ev K (depInProof 2 22) x (D p K I f) *
        ((z + U 2).coeff 0 ^ (N - Finsupp.weight (clearing p) I) *
          ∏ v ∈ I.support, slotNumer (z + U 2)
            (U v.1.1.castSucc - U 2 * x v.1.1) v.1.2 ^ I v) := by
  intro F
  refine (shifted_derivatives z x U u hu N f hf).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hi
  have hpow : (z + U 2).coeff 0 ^ N =
      (z + U 2).coeff 0 ^ (N - Finsupp.weight (clearing p) I) *
        (z + U 2).coeff 0 ^ Finsupp.weight (clearing p) I := by
    rw [← pow_add,Nat.sub_add_cancel (hI I hi)]
  rw [hpow,mul_left_comm]
  simp only [displacement_cleared z x U u hu,ev,aeval_monomial,map_one,one_mul,
    Finsupp.prod,mul_pow,Finset.prod_mul_distrib,← pow_mul,Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply,Finsupp.sum,smul_eq_mul,Nat.mul_comm (I _),mul_assoc]

#print axioms transfer_identity
end
end Arithmetic.WittCoordinateVanishing.Buchi06
