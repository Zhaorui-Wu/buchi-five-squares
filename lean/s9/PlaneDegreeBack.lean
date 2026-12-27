import RestoreBudget

open Polynomial
namespace Buchi.S9

variable {k : Type} [Field k]

/-- After both coordinates are scaled, set x = 1 and keep y. The images
    of x^j y^i are y^i t^(j+i), so distinct monomials remain distinct. -/
private theorem plane_joint_degree (p : ℕ) (U : k[X][X]) :
    (joint (mapRingHom (C : k →+* k[X])) U).natDegree ≤
      (pairScale k 21 p (MvPolynomial.C (U.map MvPolynomial.C))).natDegree := by
  let π : PairSlots k 21 →+* k[X][X] :=
    (mapRingHom ((C.comp (evalRingHom 1)).comp MvPolynomial.constantCoeff)).comp
      MvPolynomial.constantCoeff
  let φ := ((mapRingHom π).comp (pairScale k 21 p)).comp
    (MvPolynomial.C.comp (mapRingHom (MvPolynomial.C : k[X] →+* Slots k 21)))
  let ψ := joint (mapRingHom (C : k →+* k[X]))
  have h : ψ = φ := by
    apply Polynomial.ringHom_ext
    · suffices ψ.comp C = φ.comp C from fun r => DFunLike.congr_fun this r
      apply Polynomial.ringHom_ext
      · intro c
        simp [ψ, φ, π, joint, pairScale, rawScale]
      · simp [ψ, φ, π, joint, pairScale, rawScale]
    · simp [ψ, φ, π, joint, pairScale, rawScale]
  rw [show joint (mapRingHom (C : k →+* k[X])) U = φ U from DFunLike.congr_fun h U]
  exact natDegree_map_le

/-- Read the leading coefficient in each row of the expanded plane equation
    and cancel the common positive factor p^21 in its weight. -/
theorem planeLift_degree_back (p : ℕ) (hp : 0 < p) (V : k[X][X]) (d : ℕ)
    (h : (pairScale k 21 p (planeLift k p (curveStar (p^21) V))).natDegree ≤ d * p^21) :
    ∀ i ∈ V.support, (V.coeff i).natDegree + i ≤ d := by
  have hP := pow_pos hp 21
  have hd := plane_joint_degree p (expand k[X] (p^21) (curveStar (p^21) V))
  rw [map_expand] at hd
  intro i hi
  apply Nat.le_of_mul_le_mul_right _ hP
  rw [Nat.add_mul]
  apply le_trans _ (hd.trans h)
  apply le_natDegree_of_ne_zero
  intro hz
  have he := congrArg (fun g : k[X][X] => g.coeff (i * p^21)) hz
  rw [joint_coeff, coe_mapRingHom, coeff_map, coeff_expand_mul hP, curveStar,
    coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coeff_expand_mul hP,
    coeff_zero, C_eq_zero] at he
  exact leadingCoeff_ne_zero.mpr (mem_support_iff.mp hi) he

#print axioms planeLift_degree_back
end Buchi.S9
