import Mathlib

/-! Replace a uniformizing power series by X without changing orders. -/
namespace Buchi.S4

open PowerSeries

theorem uniformSubst {k : Type} [Field k] (g : PowerSeries k) (hg : g.constantCoeff ≠ 0) :
    ∃ φ : PowerSeries k →ₐ[k] PowerSeries k,
      φ (X*g) = X ∧ ∀ f, (φ f).order = f.order := by
  let P := X*g
  have hP : P.constantCoeff = 0 := by simp [P]
  have hu : IsUnit (P.coeff 1) := by
    have he : P.coeff 1 = g.constantCoeff := by
      simp [P]
    exact he.symm ▸ isUnit_iff_ne_zero.mpr hg
  let Q := P.substInvOfIsUnit hu
  have hQ : Q.constantCoeff = 0 := constantCoeff_substInvOfIsUnit P hu
  have hsub : HasSubst Q := HasSubst.of_constantCoeff_zero' hQ
  refine ⟨substAlgHom hsub, ?_, ?_⟩
  · rw [coe_substAlgHom]
    exact P.subst_substInvOfIsUnit_right hP hu
  intro f
  rw [coe_substAlgHom]
  have hinv : PowerSeries.subst P (f.subst Q) = f := by
    rw [subst_comp_subst_apply hsub (HasSubst.of_constantCoeff_zero' hP) f,
      show Q.subst P = X from P.subst_substInvOfIsUnit_left hP hu, X_subst]
  exact le_antisymm ((le_order_subst_left' (φ := f.subst Q) hP).trans_eq (congrArg PowerSeries.order hinv))
    (le_order_subst_left' hQ)

#print axioms uniformSubst

end Buchi.S4
