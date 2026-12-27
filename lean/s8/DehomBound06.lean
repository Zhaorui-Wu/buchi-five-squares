import Dehomogenize06

open BuchiS8 MvPolynomial WittVector
open WittVectorDegrees hiding aevalIdentity ev
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open WittVectorDegrees.WeightedHomogeneousComponentEqZeroTheory

namespace Arithmetic.WittCoordinateVanishing.Buchi06
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem scalePair (i : Fin 2) :
    WittVector.map (aevalIdentity_26 (R := K) (baseWeight p)).toRingHom
      (aevalIdentity p (depInProof 2 22) K i) =
    teichmuller p Polynomial.X * WittVector.map Polynomial.C
      (aevalIdentity p (depInProof 2 22) K i) := by
  rw [← Buchi.Witt.scale_eq]
  apply WittVector.ext
  intro j
  simp only [map_coeff, Buchi.Witt.scaleSlots, coeff_mk, aevalIdentity]
  split
  · erw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aevalIdentity_26, aeval_X]
    exact mul_comm _ _
  · simp

private theorem scaledSlot (z : WittVector p K) (i : Fin 2) (j : ℕ) :
    let b := (WittVector.map C z * aevalIdentity p (depInProof 2 22) K i).coeff j
    aevalIdentity_26 (baseWeight p) b =
      Polynomial.X ^ (p^j) * Polynomial.C b := by
  have hc : WittVector.map (aevalIdentity_26 (R := K) (baseWeight p)).toRingHom
      (WittVector.map C z) = WittVector.map Polynomial.C
        (WittVector.map (C : K →+* MvPolynomial XY K) z) := by
    apply WittVector.ext
    intro n
    simp [aevalIdentity_26, Polynomial.algebraMap_apply, algebraMap_eq]
  dsimp only
  rw [← map_coeff Polynomial.C]
  change (aevalIdentity_26 (R := K) (baseWeight p)).toRingHom _ = _
  rw [← map_coeff, map_mul, hc, scalePair, mul_left_comm, ← map_mul, ← Buchi.Witt.scale_eq]
  rfl

theorem dehom_slot (z : WittVector p K) (v : Pos) :
    PolynomialCondition (baseWeight p) (raw3 p v) (dehom z (X v)) := by
  rcases v with ⟨⟨i,j⟩,hj⟩
  by_cases hl : i.val = 2
  · have eq : (⟨(i,j),hj⟩ : Pos) = oldZ j hj := Subtype.ext (Prod.ext (Fin.ext hl) rfl)
    rw [eq, dehom_Z]
    exact PolynomialCondition.C _ _
  let i' : Fin 2 := ⟨i.val, by omega⟩
  have hi : i = i'.castSucc := Fin.ext rfl
  let b := (WittVector.map C z * aevalIdentity p (depInProof 2 22) K i').coeff j
  have e : dehom z (X (⟨(i,j),hj⟩ : Pos)) = b := by
    erw [dehom, ev, aeval_X]
    change (chart _ _ i).coeff j = _
    rw [hi, chart_first]
  rw [e]
  change PolynomialCondition (baseWeight p) (p^j) b
  by_cases hb : b = 0
  · rw [hb]; exact PolynomialCondition.aevalIff _
  rw [polynomialConditionIffWeighted, ← aevalIdentityEqWeightedTotalDegree hb]
  have he : aevalIdentity_26 (baseWeight p) b = Polynomial.X ^ (p^j) * Polynomial.C b :=
    scaledSlot z i' j
  rw [he]
  exact (Polynomial.natDegree_mul_le).trans (by simp)

omit [Fact p.Prime] in
private theorem polyPow {d : ℕ} {f : MvPolynomial XY K}
    (hf : PolynomialCondition (baseWeight p) d f) (n : ℕ) :
    PolynomialCondition (baseWeight p) (n*d) (f^n) := by
  induction n with
  | zero => simpa using (PolynomialCondition.C (w := baseWeight p) 0 (1 : K))
  | succ n ih =>
    rw [Nat.succ_mul, pow_succ]
    exact ih.mul hf

theorem dehom_bound (z : WittVector p K) {G : MvPolynomial Pos K} {d : ℕ}
    (hG : ExpCardCondition (raw3 p) G d) :
    ExpCardCondition (baseWeight p) (dehom z G) d := by
  classical
  change PolynomialCondition (baseWeight p) d (dehom z G)
  rw [G.as_sum, map_sum]
  apply PolynomialCondition.mprInProof
  intro a ha
  rw [monomial_eq, Finsupp.prod, map_mul, map_prod]
  have hc : dehom z (C (G.coeff a)) = C (G.coeff a) := (dehom z).commutes _
  rw [hc]
  apply PolynomialCondition.mono _ (show 0 + Finsupp.weight (raw3 p) a ≤ d by
    rw [zero_add]; exact hG a ha)
  apply (PolynomialCondition.C 0 _).mul
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, map_pow]
  exact PolynomialCondition.inlMemInr fun v _ => polyPow (dehom_slot z v) (a v)

#print axioms dehom_bound
end
end Arithmetic.WittCoordinateVanishing.Buchi06
