import SpecializeFactor
import SpecializeProducts
open Polynomial NumberField Module MordellPlaneCurves.AbcStatement
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers

variable {E : IntermediateField ℚ AA} [NumberField E] {k d : ℕ} {Y : ℝ}

private theorem localScalar (x : E) (hd : 0 < d) (hY : 0 ≤ Y) (he : (d:ℝ) ≤ Real.exp Y)
    (ha : ∀ σ : E →+* ℂ, ‖σ ((d:E)*x)‖ ≤ Real.exp Y)
    (hf : ∀ p : FinitePlace E, p ((d:E)*x) ≤ 1) : absoluteLogHeight x ≤ Y := by
  let f : Fin 2 → E := ![(d:E)*x,(d:E)]
  have hb : tuple f ≤ Y := by
    apply basisBound f hY
    · intro σ j
      fin_cases j
      · exact ha σ
      · change ‖σ (d:E)‖ ≤ _
        rwa [map_natCast,Complex.norm_natCast]
    · intro p j
      fin_cases j
      · exact hf p
      · change p (d:E) ≤ _
        rw [← FinitePlace.norm_embedding_eq]
        exact FinitePlace.norm_le_one E p.maximalIdeal (⟨_,isIntegral_natCast d⟩ : 𝓞 E)
  have hq := Height.logHeight₁_div_eq_logHeight ((d:E)*x) d
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd.ne'),
    show ![(d:E)*x,(d:E)] = affine f ∘ some from rfl] at hq
  unfold absoluteLogHeight
  rw [hq]
  exact (div_le_div_of_nonneg_right (Height.logHeight_comp_le _ _) (by positivity)).trans hb

/-- Height of a coefficient after exact polynomial division. No bound on
the denominator polynomial besides its nonzero leading coefficient is used. -/
theorem quotientHeight (p q : Polynomial E) (hp : p ≠ 0) (hk : (p*q).natDegree ≤ k)
    (hc : ∀ j, House ((p*q).coeff j:AA) d Y) (i : ℕ) :
    absoluteLogHeight (q.coeff i) ≤
      Y + (k + ((k+1) + Y)) + absoluteLogHeight p.leadingCoeff := by
  have hy := (hc 0).nonneg
  have hlc := leadingCoeff_ne_zero.mpr hp
  have ht := Height.logHeight₁_mul_le (p.leadingCoeff * q.coeff i) p.leadingCoeff⁻¹
  rw [Height.logHeight₁_inv,mul_right_comm,mul_inv_cancel₀ hlc,one_mul] at ht
  have ht' : absoluteLogHeight (q.coeff i) ≤ absoluteLogHeight (p.leadingCoeff*q.coeff i) +
      absoluteLogHeight p.leadingCoeff := by
    unfold absoluteLogHeight
    rw [← add_div]
    exact div_le_div_of_nonneg_right ht (by positivity)
  apply ht'.trans (add_le_add ?_ le_rfl)
  apply localScalar _ (hc 0).pos (by positivity)
    ((hc 0).den.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))))
  · intro σ
    let : Algebra E ℂ := σ.toAlgebra
    have : Algebra.IsAlgebraic E AA := Algebra.IsAlgebraic.tower_top (K := ℚ) E
    let τ : AA →ₐ[E] ℂ := IsAlgClosed.lift
    have hprod : (p.map σ * q.map σ).natDegree ≤ k := by
      rw [← Polynomial.map_mul]
      exact natDegree_map_le.trans hk
    have hquot := quotientArch (p.map σ) (q.map σ) i (natDegree_map_le.trans (quotientDegree hp hk))
      hprod (Y := Y) (by
        intro j
        rw [← Polynomial.map_mul,coeff_map]
        have hσ : τ ((p*q).coeff j) = σ ((p*q).coeff j) := τ.commutes _
        rw [← hσ]
        exact (hc j).arch τ.toRingHom)
    rw [leadingCoeff_map_of_injective σ.injective,coeff_map,← map_mul] at hquot
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,Real.exp_add]
    exact mul_le_mul (hc 0).den hquot (norm_nonneg _) (Real.exp_pos _).le
  · intro v
    apply quotientFinite p q v.val (FinitePlace.add_le v)
    intro j
    have hi : IsIntegral ℤ ((d:E)*(p*q).coeff j) := by
      apply (isIntegral_algebraMap_iff (R := ℤ) (A := E) (B := AA)).mp
      rw [map_mul,map_natCast]
      exact (hc j).integral
    change v ((d:E)*(p*q).coeff j) ≤ 1
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one E v.maximalIdeal (⟨_,hi⟩ : 𝓞 E)

#print axioms quotientHeight
end Buchi.S4.Window.NF
