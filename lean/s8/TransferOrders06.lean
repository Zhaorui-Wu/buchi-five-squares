import TransferPoly06

open MvPolynomial WittVector
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open WittVectorDegrees.WeightedHomogeneousComponentEqZeroTheory

namespace Arithmetic.WittCoordinateVanishing.Buchi06
noncomputable section
variable (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S]

private theorem transfer_scale_id (i : Fin 3) :
    WittVector.map (aevalIdentity_26 (R := S) (raw3 p)).toRingHom
      (aevalIdentity p (depInProof 3 22) S i) =
    teichmuller p Polynomial.X * WittVector.map Polynomial.C
      (aevalIdentity p (depInProof 3 22) S i) := by
  rw [← Buchi.Witt.scale_eq]
  apply WittVector.ext
  intro j
  simp only [map_coeff, Buchi.Witt.scaleSlots, coeff_mk, aevalIdentity]
  split
  · erw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aevalIdentity_26, aeval_X]
    exact mul_comm _ _
  · simp

omit [Fact p.Prime] in
private theorem transfer_min_weight (G : MvPolynomial Pos S) (n : ℕ)
    (hg : Polynomial.X^n ∣ aevalIdentity_26 (raw3 p) G) :
    ∀ J ∈ G.support, n ≤ Finsupp.weight (raw3 p) J := by
  intro J hJ
  by_contra! h
  have hz := Polynomial.X_pow_dvd_iff.mp hg _ h
  rw [aevalIdentityEqWeightedHomogeneous] at hz
  have he := congrArg (fun F : MvPolynomial Pos S => F.coeff J) hz
  exact mem_support_iff.mp hJ (by simpa [coeff_weightedHomogeneousComponent] using he)

/-- The denominator vector is unrestricted. Scaling just the numerator
increment suffices, since the cleared inverse commutes with [T]. -/
private theorem transfer_slot_dvd (Z : WittVector p (MvPolynomial Pos S))
    (x : Pt p (Fin 2) S) (i : Fin 2) (j : ℕ) :
    let U := aevalIdentity p (depInProof 3 22) S
    Polynomial.X^(p^j) ∣ aevalIdentity_26 (raw3 p)
      (slotNumer Z (U i.castSucc - U 2 * WittVector.map C (x i)) j) := by
  intro U
  let φ := (aevalIdentity_26 (R := S) (raw3 p)).toRingHom
  let V := WittVector.map Polynomial.C (U i.castSucc) -
    WittVector.map Polynomial.C (U 2) * WittVector.map φ (WittVector.map C (x i))
  have he : WittVector.map φ (U i.castSucc - U 2 * WittVector.map C (x i)) =
      teichmuller p Polynomial.X * V := by
    rw [map_sub, map_mul, transfer_scale_id, transfer_scale_id, mul_assoc, ← mul_sub]
  change Polynomial.X^(p^j) ∣ φ _
  rw [slotNumer_map, he, slotNumer, mul_left_comm, ← Buchi.Witt.scale_eq]
  exact dvd_mul_right _ _

theorem transfer_slot_order (z : WittVector p S) (x : Pt p (Fin 2) S)
    (i : Fin 2) (j : ℕ) :
    let U := aevalIdentity p (depInProof 3 22) S
    ∀ J ∈ (slotNumer (WittVector.map C z + U 2)
      (U i.castSucc - U 2 * WittVector.map C (x i)) j).support,
      p^j ≤ Finsupp.weight (raw3 p) J := by
  intro U
  exact transfer_min_weight p _ _ (transfer_slot_dvd p _ x i j)

theorem transferPoly_order (z : WittVector p S) (x : Pt p (Fin 2) S) (N : ℕ)
    (I : XY →₀ ℕ) :
    ∀ J ∈ (transferPoly p z x N I).support,
      Finsupp.weight (baseWeight p) I ≤ Finsupp.weight (raw3 p) J := by
  apply transfer_min_weight
  simp only [transferPoly, map_mul, map_prod, map_pow, Finsupp.weight_apply, Finsupp.sum,
    smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  apply dvd_mul_of_dvd_right
  apply Finset.prod_dvd_prod_of_dvd
  intro v _
  rw [mul_comm (I v), pow_mul]
  exact pow_dvd_pow_of_dvd (transfer_slot_dvd p _ x _ _) _

#print axioms transfer_slot_order
#print axioms transferPoly_order
end
end Arithmetic.WittCoordinateVanishing.Buchi06
