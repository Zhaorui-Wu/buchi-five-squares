import TransferPoly06
import DehomBound06

open MvPolynomial WittVector
open WittVectorDegrees hiding aevalIdentity ev
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open WittVectorDegrees.WeightedHomogeneousComponentEqZeroTheory

namespace Arithmetic.WittCoordinateVanishing.Buchi06
noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime]

/-- Scale the two moving increments, leaving the denominator increment fixed. -/
private def movingWeight (p : ℕ) (i : Pos) := if i.1.1.val = 2 then 0 else p^i.1.2

private def transferScale (p : ℕ) (k : Type) [Field k] :
    MvPolynomial Pos (MvPolynomial XY k) →+* MvPolynomial Pos (Polynomial (MvPolynomial XY k)) :=
  eval₂Hom (C.comp (aevalIdentity_26 (baseWeight p)).toRingHom)
    (fun i => C Polynomial.X ^ movingWeight p i * X i)

private def transferConst (k : Type) [Field k] :
    MvPolynomial Pos (MvPolynomial XY k) →+* MvPolynomial Pos (Polynomial (MvPolynomial XY k)) :=
  MvPolynomial.map Polynomial.C

omit [Fact p.Prime] in
private theorem transferScale_coeff (q : MvPolynomial Pos (MvPolynomial XY k)) (J : Pos →₀ ℕ) :
    (transferScale p k q).coeff J = Polynomial.X ^ Finsupp.weight (movingWeight p) J *
      aevalIdentity_26 (baseWeight p) (q.coeff J) := by
  classical
  induction q using MvPolynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, mul_add]
  | monomial d a =>
    simp only [transferScale, eval₂Hom_monomial, RingHom.comp_apply, Finsupp.prod,
      mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
      ← map_pow, ← map_prod, prod_X_pow_eq_monomial, ← mul_assoc, ← map_mul, coeff_C_mul,
      coeff_monomial, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    split
    · subst d
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.mul_comm (J _),
        one_mul, mul_comm]
    · simp

private theorem scale_numerator {A : Type} [CommRing A] (t : A)
    (z x : WittVector p A) (j : ℕ) :
    slotNumer z (teichmuller p t * x) j = t^(p^j) * slotNumer z x j := by
  unfold slotNumer
  rw [mul_left_comm, ← Buchi.Witt.scale_eq]
  rfl

private theorem scale_transfer_product {R T : Type} [CommRing R] [CommRing T]
    (δ ι : R →+* T) (t : T) (z : WittVector p R) (U : Fin 3 → WittVector p R)
    (Y : Fin 2 → WittVector p R) (n : ℕ) (I : XY →₀ ℕ)
    (hZ : ∀ j, δ (z.coeff j) = ι (z.coeff j))
    (h2 : ∀ j, δ ((U 2).coeff j) = ι ((U 2).coeff j))
    (hU : ∀ (i : Fin 2) j, δ ((U i.castSucc).coeff j) =
       t ^ (p^j) * ι ((U i.castSucc).coeff j))
    (hY : ∀ (i : Fin 2) j, δ ((Y i).coeff j) = t ^ (p^j) * ι ((Y i).coeff j)) :
    let H := fun v : XY => slotNumer (z + U 2) (U v.1.1.castSucc - U 2 * Y v.1.1) v.1.2
    let q := (z + U 2).coeff 0 ^ n * ∏ v ∈ I.support, H v ^ I v
    δ q = t ^ Finsupp.weight (baseWeight p) I * ι q := by
  let Z := z + U 2
  have h₂ : WittVector.map δ (U 2) = WittVector.map ι (U 2) := WittVector.ext h2
  have hz : WittVector.map δ Z = WittVector.map ι Z := by
    have hz' : WittVector.map δ z = WittVector.map ι z := WittVector.ext hZ
    rw [show Z = z + U 2 from rfl, map_add, map_add, hz', h₂]
  have hu (i : Fin 2) : WittVector.map δ (U i.castSucc) =
      teichmuller p t * WittVector.map ι (U i.castSucc) := by
    rw [← Buchi.Witt.scale_eq]
    exact WittVector.ext (hU i)
  have hy (i : Fin 2) : WittVector.map δ (Y i) = teichmuller p t * WittVector.map ι (Y i) := by
    rw [← Buchi.Witt.scale_eq]
    exact WittVector.ext (hY i)
  let H := fun v : XY => slotNumer Z (U v.1.1.castSucc - U 2 * Y v.1.1) v.1.2
  have hh (v : XY) : δ (H v) = t ^ baseWeight p v * ι (H v) := by
    unfold H
    rw [slotNumer_map, slotNumer_map, hz, map_sub, map_mul, hu, h₂, hy,
      mul_left_comm (WittVector.map ι (U 2)), ← mul_sub, ← map_mul, ← map_sub,
      scale_numerator]
    rfl
  have h₀ : δ (Z.coeff 0) = ι (Z.coeff 0) := by rw [← map_coeff, hz, map_coeff]
  change δ (Z.coeff 0 ^ n * ∏ v ∈ I.support, H v ^ I v) =
    t ^ Finsupp.weight (baseWeight p) I * ι (Z.coeff 0 ^ n * ∏ v ∈ I.support, H v ^ I v)
  simp only [map_mul, map_pow, map_prod, h₀, hh, mul_pow, Finset.prod_mul_distrib,
    ← pow_mul, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum,
    smul_eq_mul, Nat.mul_comm (I _)]
  exact mul_left_comm _ _ _

private theorem transfer_scale (z : WittVector p k) (N : ℕ) (I : XY →₀ ℕ) :
    let q := transferPoly p (WittVector.map C z) (aevalIdentity p (depInProof 2 22) k) N I
    transferScale p k q = C Polynomial.X ^ Finsupp.weight (baseWeight p) I *
      MvPolynomial.map Polynomial.C q := by
  refine scale_transfer_product (R := MvPolynomial Pos (MvPolynomial XY k))
    (T := MvPolynomial Pos (Polynomial (MvPolynomial XY k))) (transferScale p k)
    (transferConst k) (C Polynomial.X) (WittVector.map C (WittVector.map C z))
    (aevalIdentity p (depInProof 3 22) (MvPolynomial XY k))
    (fun i => WittVector.map C (aevalIdentity p (depInProof 2 22) k i))
    (N - Finsupp.weight (clearing p) I) I ?_ ?_ ?_ ?_
  · intro j
    simp [transferScale, transferConst, aevalIdentity_26, Polynomial.algebraMap_apply, algebraMap_eq]
  · intro j
    simp only [aevalIdentity, coeff_mk]
    split
    · erw [transferScale, eval₂Hom_X', transferConst, MvPolynomial.map_X]
      simp [movingWeight]
    · simp
  · intro i j
    simp only [aevalIdentity, coeff_mk]
    split
    · erw [transferScale, eval₂Hom_X', transferConst, MvPolynomial.map_X]
      simp [movingWeight, show i.val ≠ 2 by omega]
    · simp
  · intro i j
    simp only [aevalIdentity, map_coeff, coeff_mk]
    split
    · erw [transferScale, eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aevalIdentity_26, aeval_X, transferConst, MvPolynomial.map_C]
      rw [map_mul, map_pow, mul_comm]
      rfl
    · simp

/-- Coefficients of the chart transition do not increase base weight:
the two moving increments account for the remaining homogeneous degree. -/
theorem transferPoly_degree (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (z : WittVector p k) (N : ℕ) (I : XY →₀ ℕ) (J : Pos →₀ ℕ) :
    ExpCardCondition (baseWeight p)
      ((transferPoly p (WittVector.map C z) (aevalIdentity p (depInProof 2 22) k) N I).coeff J)
      (Finsupp.weight (baseWeight p) I) := by
  let q := transferPoly p (WittVector.map C z) (aevalIdentity p (depInProof 2 22) k) N I
  change PolynomialCondition (baseWeight p) (Finsupp.weight (baseWeight p) I) (q.coeff J)
  by_cases hn : q.coeff J = 0
  · rw [hn]; exact PolynomialCondition.aevalIff _
  rw [polynomialConditionIffWeighted, ← aevalIdentityEqWeightedTotalDegree hn]
  have h : transferScale p k q = C Polynomial.X ^ Finsupp.weight (baseWeight p) I *
      MvPolynomial.map Polynomial.C q := transfer_scale z N I
  have he := congrArg (fun u => u.coeff J) h
  rw [transferScale_coeff, ← map_pow, coeff_C_mul, MvPolynomial.coeff_map] at he
  have hz : Polynomial.X ^ Finsupp.weight (baseWeight p) I * Polynomial.C (q.coeff J) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Polynomial.C_ne_zero.mpr hn)
  have hd : aevalIdentity_26 (baseWeight p) (q.coeff J) ∣
      Polynomial.X ^ Finsupp.weight (baseWeight p) I * Polynomial.C (q.coeff J) := by
    rw [← he]
    exact dvd_mul_left _ _
  exact (Polynomial.natDegree_le_of_dvd hd hz).trans (Polynomial.natDegree_mul_le.trans (by simp))

end
end Arithmetic.WittCoordinateVanishing.Buchi06
