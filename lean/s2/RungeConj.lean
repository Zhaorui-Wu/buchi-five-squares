import Mathlib

/-! A rational irreducible binary form has just one Galois orbit of
finite slopes if it has any finite zero. The form Y (the point at
infinity) is excluded by the finite-zero hypothesis, not by assuming
that the degree of F(X,1) equals the homogeneous degree. -/

open MvPolynomial
open scoped Polynomial
namespace Buchi.S2
noncomputable section

local notation "R" => MvPolynomial (Fin 2) ℚ
variable {F : R} {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K] {u v w r : K}

private lemma runge_dehom_irr {p : ℚ[X]}
    (hi : Irreducible F) (hh : F.IsHomogeneous d)
    (hp : aeval ![Polynomial.X,1] F = p)
    (hu : Polynomial.aeval u p = 0) : Irreducible p := by
  have he := Polynomial.homogenize_eq_of_isHomogeneous hh hp
  have hn : p ≠ 0 := fun hz => hi.ne_zero (by rw [← he,hz,Polynomial.homogenize_zero])
  have hd : p.natDegree ≤ d := by
    rw [← hp]
    simpa only [mul_one] using aeval_natDegree_le F hh.totalDegree_le
      ![Polynomial.X,1] (n := 1) (by intro i; fin_cases i <;> simp)
  refine ⟨fun h => (h.map (Polynomial.aeval u)).ne_zero hu,?_⟩
  intro a b hab
  have hne : a ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hab ▸ hn)
  rw [hab,Polynomial.natDegree_mul hne.1 hne.2] at hd
  have hb : b.natDegree ≤ d-a.natDegree := by omega
  have hprod : F = a.homogenize a.natDegree * b.homogenize (d-a.natDegree) := by
    rw [← Polynomial.homogenize_mul _ _ le_rfl hb,Nat.add_sub_of_le (by omega),← hab,he]
  rcases hi.isUnit_or_isUnit hprod with ha|hb'
  · left
    simpa only [Polynomial.aeval_homogenize_X_one a le_rfl] using
      ha.map (aeval ![Polynomial.X,1] : R →ₐ[ℚ] ℚ[X])
  · right
    simpa only [Polynomial.aeval_homogenize_X_one b hb] using
      hb'.map (aeval ![Polynomial.X,1] : R →ₐ[ℚ] ℚ[X])

private lemma runge_slope_zero (hh : F.IsHomogeneous d)
    (hv : v ≠ 0) (hp : aeval ![u,v] F = 0) :
    Polynomial.aeval (u/v) (aeval ![Polynomial.X,1] F : ℚ[X]) = 0 := by
  have hd : (aeval ![Polynomial.X,1] F : ℚ[X]).natDegree ≤ d := by
    simpa only [mul_one] using aeval_natDegree_le F hh.totalDegree_le
      ![Polynomial.X,1] (n := 1) (by intro i; fin_cases i <;> simp)
  rw [aeval_def,eval₂_eq_eval_map,
    ← Polynomial.homogenize_eq_of_isHomogeneous hh rfl,← Polynomial.homogenize_map,
    Polynomial.eval_homogenize (Polynomial.natDegree_map_le.trans hd) _ hv] at hp
  rw [Polynomial.aeval_def,← Polynomial.eval_map]
  exact (mul_eq_zero.mp hp).resolve_right (pow_ne_zero _ hv)

theorem runge_conj [Normal ℚ K] (hi : Irreducible F) (hh : F.IsHomogeneous d)
    (hv : v ≠ 0) (hr : r ≠ 0) (hp : aeval ![u,v] F = 0) (hq : aeval ![w,r] F = 0) :
    ∃ σ : K ≃ₐ[ℚ] K, w/r = σ (u/v) := by
  have hu := runge_slope_zero hh hv hp
  have hw := runge_slope_zero hh hr hq
  have hir := runge_dehom_irr hi hh rfl hu
  have he : IsConjRoot ℚ (w/r) (u/v) :=
    (minpoly.eq_of_irreducible hir hw).symm.trans (minpoly.eq_of_irreducible hir hu)
  obtain ⟨σ,hσ⟩ := he.exists_algEquiv
  exact ⟨σ,hσ.symm⟩

#print axioms runge_conj
end
end Buchi.S2
