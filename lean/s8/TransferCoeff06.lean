import TransferPoly06
import Dehomogenize06

open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace Arithmetic.WittCoordinateVanishing.Buchi06

/-- Read the J-th coefficient of the transfer identity. No support
    assumption on J is required: outside the support D is zero. -/
theorem transfer_coeff {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    (z : WittVector p K) (N : ℕ) (f : MvPolynomial XY K) (F : MvPolynomial Pos K)
    (hs : (∑ J ∈ (isRelPrimeBind p (depInProof 3 22) K F).support,
        C (dehom z (D p K J F)) * (monomial J 1 : MvPolynomial Pos (MvPolynomial XY K))) =
      ∑ I ∈ (isRelPrimeBind p (depInProof 2 22) K f).support,
        C (D p K I f) * transferPoly p (WittVector.map C z)
          (aevalIdentity p (depInProof 2 22) K) N I)
    (J : Pos →₀ ℕ) :
    dehom z (D p K J F) =
      ∑ I ∈ (isRelPrimeBind p (depInProof 2 22) K f).support,
        D p K I f * (transferPoly p (WittVector.map C z)
          (aevalIdentity p (depInProof 2 22) K) N I).coeff J := by
  classical
  have h := congrArg (fun g : MvPolynomial Pos (MvPolynomial XY K) => g.coeff J) hs
  simp only [coeff_sum,coeff_C_mul] at h
  rw [← h,Finset.sum_eq_single J]
  · simp [coeff_monomial]
  · intro j _ hj
    simp [coeff_monomial,hj]
  · intro hj
    have hz : D p K J F = 0 := not_ne_iff.mp (mt mem_support_iff.mpr hj)
    rw [hz,map_zero,zero_mul]

#print axioms transfer_coeff
end Arithmetic.WittCoordinateVanishing.Buchi06
