import Eliminate06
open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Arithmetic.WittCoordinateVanishing.Buchi06
variable {ι : Type} (p : ℕ) [Fact p.Prime] (dep : ι → ℕ)
    {K E : Type} [Field K] [Field E] (f : K →+* E)

theorem D_map (I : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) :
    D p E I (map f Q) = map f (D p K I Q) := by
  let φ : idealMvPowerSeries (idealMvPowerSeries K dep) dep →+*
      idealMvPowerSeries (idealMvPowerSeries E dep) dep := map (map f)
  have hv (l : ι) : WittVector.map φ (aevalIdentity p dep (idealMvPowerSeries K dep) l) =
      aevalIdentity p dep (idealMvPowerSeries E dep) l := by
    apply WittVector.ext
    intro j
    by_cases h : j < dep l <;> simp [WittVector.map_coeff, φ, aevalIdentity, h]
    exact MvPolynomial.map_X _ _
  have hc (l : ι) : WittVector.map φ (WittVector.map C (aevalIdentity p dep K l)) =
      WittVector.map C (aevalIdentity p dep E l) := by
    apply WittVector.ext
    intro j
    by_cases h : j < dep l <;> simp [WittVector.map_coeff, φ, aevalIdentity, h]
    exact MvPolynomial.map_X _ _
  have he : φ.comp (isRelPrimeBind p dep K).toRingHom =
      (isRelPrimeBind p dep E).toRingHom.comp (map f) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [isRelPrimeBind, ev, φ, MvPolynomial.algebraMap_eq]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        isRelPrimeBind, ev, aeval_X, Pi.add_apply, Pt.map, map_X]
      rw [← WittVector.map_coeff, map_add, hv, hc]
  change (isRelPrimeBind p dep E (map f Q)).coeff I =
    map f ((isRelPrimeBind p dep K Q).coeff I)
  rw [← MvPolynomial.coeff_map]
  exact congrArg (fun x : idealMvPowerSeries (idealMvPowerSeries E dep) dep => x.coeff I) (DFunLike.congr_fun he Q).symm

theorem ideal_map (c : ℝ) (Q : idealMvPowerSeries K dep) :
    idealDep p c (map f Q) =
      Ideal.span (map f '' {x | ∃ I, asIdealEqP p 1 I ≤ c ∧ x = D p K I Q}) := by
  unfold idealDep
  congr 1
  ext z
  constructor
  · rintro ⟨I, hi, rfl⟩
    exact ⟨_, ⟨I, hi, rfl⟩, (D_map p dep f I Q).symm⟩
  · rintro ⟨w, ⟨I, hi, rfl⟩, rfl⟩
    exact ⟨I, hi, (D_map p dep f I Q).symm⟩

#print axioms ideal_map
end Arithmetic.WittCoordinateVanishing.Buchi06
