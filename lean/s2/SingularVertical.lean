import SingularF
import MordellReturn

open Buchi.S4 MvPolynomial
namespace Buchi.S2

private lemma vertical_coeff_bound {F : MvPolynomial (Fin 2) ℤ} {L : ℝ}
    (hl : 1+coeffLogSup F ≤ L) (e : Fin 2 →₀ ℕ) :
    |(F.coeff e : ℝ)| ≤ Real.exp L := by
  let b := max (F.support.sup fun m => (F.coeff m).natAbs) 1
  have he : (F.coeff e).natAbs ≤ b := by
    by_cases hm : e ∈ F.support
    · exact (Finset.le_sup (f := fun m => (F.coeff m).natAbs) hm).trans (le_max_left _ _)
    · simp [notMem_support_iff.mp hm]
  have hv : Real.log (b:ℝ) ≤ L := by
    change coeffLogSup F ≤ L
    linarith
  have hb : 0 < (b:ℝ) := by unfold b; positivity
  apply le_trans _ ((Real.log_le_iff_le_exp hb).mp hv)
  simpa using (Nat.cast_le (α := ℝ)).mpr he

/-- If the first coordinate has degree zero, the projection already
supplies a univariate relation for Z with no loss of coefficient height. -/
theorem vertical_poly {F : MvPolynomial (Fin 2) ℤ} {x z : ℤ} {L : ℝ}
    (hne : F ≠ 0) (hd : F.degreeOf 0 = 0) (hp : eval ![x,z] F = 0)
    (hl : 1+coeffLogSup F ≤ L) :
    ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.eval z = 0 ∧ ∀ k, |(p.coeff k:ℝ)| ≤ Real.exp L := by
  have he := Polynomial.eq_C_of_natDegree_eq_zero ((singularF_natDegree F).trans hd)
  refine ⟨(singularF F).coeff 0, ?_, ?_, fun k => ?_⟩
  · intro h
    rw [h, map_zero] at he
    exact hne (singularEquiv.injective (he.trans (map_zero singularEquiv).symm))
  · rw [← singularF_eval, he, Polynomial.eval₂_C] at hp
    exact hp
  · rw [singularF_map, Polynomial.coeff_map]
    change |(((uniqueAlgEquiv ℤ (Fin 1) ((finSuccEquiv ℤ 1 F).coeff 0)).coeff k):ℝ)| ≤ _
    rw [coeff_uniqueAlgEquiv, finSuccEquiv_coeff_coeff]
    exact vertical_coeff_bound hl _

#print axioms vertical_poly
end Buchi.S2
