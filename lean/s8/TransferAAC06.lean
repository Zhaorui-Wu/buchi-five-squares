import Homogenize06

open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory

namespace Arithmetic.WittCoordinateVanishing.Buchi06
noncomputable section
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

/-- The j-th Witt sum uses only slots i ≤ j. Up to that level, each
    increment has clearing weight at most (j+1) times its raw weight. -/
private theorem bind_slot_clearing (v : XY) :
    isRelPrimeBind p (depInProof 2 22) K (X v) ∈
      (WittVectorDegrees.mvPolynomialInProof_14 (MvPolynomial XY K)
        (fun i => (clearing p i : ℤ))).F (clearing p v) := by
  let u := fun i => (clearing p i : ℤ)
  let Φ := WittVectorDegrees.mvPolynomialInProof_14 (MvPolynomial XY K) u
  let γ : ℤ := v.1.2 + 1
  have hm : Monotone Φ.F := WittVectorDegrees.monotoneMvPolynomial u
  have ha : WittVectorDegrees.AnalyticAtCondition Φ γ v.1.2
      (WittVector.map C (aevalIdentity p (depInProof 2 22) K v.1.1)) := by
    intro i _
    rw [WittVector.map_coeff]
    exact hm (show 0 ≤ γ * (p : ℤ)^i by unfold γ; positivity)
      (WittVectorDegrees.mvPolynomialMembership u _)
  have hb : WittVectorDegrees.AnalyticAtCondition Φ γ v.1.2
      (aevalIdentity p (depInProof 2 22) (MvPolynomial XY K) v.1.1) := by
    intro i hi
    have hi' := hi.trans_lt v.2
    rw [aevalIdentityIdentity hi']
    apply hm _ (WittVectorDegrees.mvPolynomialMembership_2 u _)
    change (((i+1)*p^i : ℕ) : ℤ) ≤ ((v.1.2 : ℤ)+1) * (p : ℤ)^i
    exact_mod_cast Nat.mul_le_mul_right (p^i) (Nat.succ_le_succ hi)
  rw [depEqWittVector]
  have h := (ha.add hb) v.1.2 le_rfl
  simpa only [clearing, levelCost, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
    Φ, γ, u] using h

/-- The clearing budget also bounds every increment index in the actual
    AAC derivative expansion, before specialization or any truncation. -/
theorem transfer_clearing (N : ℕ) (f : MvPolynomial XY K)
    (hf : ExpCardCondition (clearing p) f N) :
    ∀ I ∈ (isRelPrimeBind p (depInProof 2 22) K f).support,
      Finsupp.weight (clearing p) I ≤ N := by
  let u := fun i => (clearing p i : ℤ)
  let Φ := WittVectorDegrees.mvPolynomialInProof_14 (MvPolynomial XY K) u
  have hc (a : K) : algebraMap K (MvPolynomial XY (MvPolynomial XY K)) a ∈ Φ.F 0 :=
    WittVectorDegrees.mvPolynomialMembership u (C a : MvPolynomial XY K)
  apply WittVectorDegrees.mvPolynomialIffPolynomialCondition.mp
  rw [aeval_unique (isRelPrimeBind p (depInProof 2 22) K)]
  refine Φ.mvPolynomialLeSupport (WittVectorDegrees.monotoneMvPolynomial u) hc u _ _ _
    (fun v _ => bind_slot_clearing p v) ?_
  intro a ha
  unfold u
  rw [WittVectorDegrees.finsuppIdentity_2]
  exact_mod_cast hf a ha

#print axioms transfer_clearing

end
end Arithmetic.WittCoordinateVanishing.Buchi06
