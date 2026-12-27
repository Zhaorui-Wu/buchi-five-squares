import BaseChange06
import Descent

open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Arithmetic.WittCoordinateVanishing.Buchi06

/-- §9 vertical elimination and descent over the actual field of coefficients.
No assumption that L is algebraically closed, infinite or perfect. -/
theorem vertical_over_field (p : ℕ) [Fact p.Prime] (hp : BuchiS8.R ^ 22 < p)
    (L : Type) [Field L] [CharP L p] (Q : MvPolynomial Vert L) (hn : Q ≠ 0)
    (hq : Q ∈ submoduleDep p _ L 1 ((100 * BuchiS8.R : ℕ):ℝ)) :
    ∃ g : Polynomial L, g.Monic ∧ g.natDegree < p^21 ∧
      Polynomial.aeval (X (top 20) : MvPolynomial Vert L) g ∈ idealDep p 41 Q := by
  classical
  let E := AlgebraicClosure L
  let f := algebraMap L E
  have hm : map f Q ≠ 0 := by
    intro he
    exact hn (MvPolynomial.map_injective f f.injective (he.trans (map_zero _).symm))
  have hd : map f Q ∈ submoduleDep p _ E 1 ((100 * BuchiS8.R : ℕ):ℝ) := by
    rw [submoduleDep, mem_restrictSupport_iff] at hq ⊢
    exact fun _ ha => hq (support_map_subset f Q ha)
  obtain ⟨G,hG,hS,hI,hD⟩ := eliminate20 p hp E _ hm hd
  rw [ideal_map p _ f 41 Q] at hI
  rw [MvPolynomial.mem_supported] at hS
  obtain ⟨g,hg,hdeg,hi⟩ := Buchi.S9.descend_univariate _ (top 20) G hG
    (fun _ hv => Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp (hS hv))) hI
  refine ⟨g,hg,?_,hi⟩
  rw [hdeg, MvPolynomial.degreeOf_lt_iff (pow_pos (Fact.out : p.Prime).pos _)]
  exact hD

#print axioms vertical_over_field
end Arithmetic.WittCoordinateVanishing.Buchi06
