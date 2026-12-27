import BridgeCurve
open Polynomial
namespace Buchi.S9
noncomputable section
variable {k σ : Type} [Field k] (p a : ℕ) [Fact p.Prime] [CharP k p]

/-- From the reduced equation F(x,y) recover the manuscript's C(X,Y)
    by powering just the ground-field coefficients. -/
def groundPower (F : k[X][X]) :=
  F.map (mapRingHom (iterateFrobenius k p a))

theorem first_curve_expand (F : k[X][X]) :
    expand (MvPolynomial σ k[X]) (p^a)
      ((curveStar (p^a) (groundPower p a F)).map MvPolynomial.C) =
      (F.map MvPolynomial.C)^(p^a) := by
  have he : (expand k (p^a)).toRingHom.comp
      (mapRingHom (iterateFrobenius k p a)) = iterateFrobenius k[X] p a := by
    apply RingHom.ext
    intro g
    change expand k (p^a) (g.map _) = g^(p^a)
    rw [← map_expand, map_iterateFrobenius_expand]
  have hm : (MvPolynomial.C : k[X] →+* MvPolynomial σ k[X]).comp
      (iterateFrobenius k[X] p a) =
        (iterateFrobenius (MvPolynomial σ k[X]) p a).comp MvPolynomial.C := by
    apply RingHom.ext
    intro g
    simp [iterateFrobenius_def]
  have hstar : curveStar (p^a) (groundPower p a F) =
      F.map (iterateFrobenius k[X] p a) := by
    rw [curveStar, groundPower, Polynomial.map_map, he]
  rw [hstar, Polynomial.map_map, hm,
    ← Polynomial.map_map, ← map_expand, map_iterateFrobenius_expand]

theorem first_curve_derivative (F : k[X][X]) (hl : 0 < F.natDegree)
    (hu : F.natDegree < p) :
    (F.map (MvPolynomial.C : k[X] →+* MvPolynomial σ k[X])).derivative ≠ 0 := by
  intro h
  have he := congrArg Polynomial.natDegree
    (expand_contract p h (Fact.out : p.Prime).ne_zero)
  rw [natDegree_expand, natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _)] at he
  have hd : p ∣ F.natDegree := he ▸ dvd_mul_left _ _
  exact (not_le.mpr hu) (Nat.le_of_dvd hl hd)

#print axioms first_curve_expand
#print axioms first_curve_derivative
end
end Buchi.S9
