import TransferEval06
import TransferIdentity06

open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace Arithmetic.WittCoordinateVanishing.Buchi06
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem transfer_sum (p : ℕ) [Fact p.Prime] [CharP K p]
    (z : WittVector p K) (hz : z.coeff 0 ≠ 0)
    (N : ℕ) (f : MvPolynomial XY K) (hf : ExpCardCondition (clearing p) f N)
    (hI : ∀ I ∈ (isRelPrimeBind p (depInProof 2 22) K f).support,
      Finsupp.weight (clearing p) I ≤ N) :
    let F := homInput p N f
    (∑ J ∈ (isRelPrimeBind p (depInProof 3 22) K F).support,
      C (dehom z (D p K J F)) * (monomial J 1 : TransferRing K)) =
    ∑ I ∈ (isRelPrimeBind p (depInProof 2 22) K f).support,
      C (D p K I f) * transferPoly p (WittVector.map C z)
        (aevalIdentity p (depInProof 2 22) K) N I := by
  intro F
  let R := TransferRing K
  let L := FractionRing R
  let σ : R →+* L := algebraMap R L
  have inj : Function.Injective σ := IsFractionRing.injective R L
  let τ : MvPolynomial XY K →+* L := σ.comp C
  let _ : Algebra K L := (τ.comp C).toAlgebra
  have hs : (σ.comp C).comp C = algebraMap K L := rfl
  let Z : WittVector p (MvPolynomial XY K) := WittVector.map C z
  let x := aevalIdentity p (depInProof 2 22) K
  let U := aevalIdentity p (depInProof 3 22) (MvPolynomial XY K)
  let Z' := WittVector.map τ Z
  let x' := fun i => WittVector.map τ (x i)
  let U' := fun i => WittVector.map σ (U i)
  have hn : (Z' + U' 2).coeff 0 ≠ 0 := by
    rw [WittVector.add_coeff_zero]
    change σ (C (Z.coeff 0)) + σ ((U 2).coeff 0) ≠ 0
    rw [← map_add, ne_eq, map_eq_zero_iff σ inj]
    intro h
    change C (C (z.coeff 0)) + (X zBase : MvPolynomial Pos (MvPolynomial XY K)) = 0 at h
    have h0 := congrArg (MvPolynomial.eval (0 : Pos → MvPolynomial XY K)) h
    simp at h0
    exact hz h0
  apply inj
  rw [map_sum,map_sum]
  refine Eq.trans ?_ ((transfer_identity Z' x' U' _ (mul_inv_cancel₀ hn) N f hf hI).trans ?_)
  · apply Finset.sum_congr rfl
    intro J _
    rw [map_mul,transfer_dehom σ hs,transfer_monomial σ p]
  · apply Finset.sum_congr rfl
    intro I _
    rw [map_mul,transfer_x σ hs p]
    congr 1
    have hm (w : WittVector p (MvPolynomial XY K)) :
        WittVector.map σ (WittVector.map C w) = WittVector.map τ w := by
      apply WittVector.ext
      intro j
      simp only [WittVector.map_coeff,τ,RingHom.comp_apply]
    simp only [transferPoly, map_mul, map_pow, map_prod,slotNumer_map,
      ← WittVector.map_coeff,map_add,map_sub,Z',x',U',Z,U,x,hm]

#print axioms transfer_sum
end
end Arithmetic.WittCoordinateVanishing.Buchi06
