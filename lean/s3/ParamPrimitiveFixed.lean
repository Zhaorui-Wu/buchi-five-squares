import ParamPrimitiveSpecialize
import ParamConjugate

/-! Rationality of the parameter at a rational nonsingular branch:
coefficientwise Galois conjugation has to preserve the inverse parameter
because the two given coordinates generate the entire function field. -/

open IntermediateField Polynomial Buchi.S4 Buchi.S4.Window AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S3.Param
local notation "KA" => AlgebraicNumbers
local notation "LS" => LaurentSeries KA

variable {E : Type} [Field E] [Algebra KA E] {t : E} {v : Fin 2 → E}
  {F W U V : Binary} {a : ℕ} {x z : ℤ}

private theorem substitute (ht : Transcendental KA t) (htop : KA⟮t⟯ = ⊤)
    {s : LS} (hs : Transcendental KA s) : ∃ φ : E →ₐ[KA] LS, φ t = s := by
  let e : RatFunc KA ≃ₐ[KA] E :=
    (RatFunc.algEquivOfTranscendental t ht).trans
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
  have he : e.symm t = RatFunc.X :=
    e.symm_apply_eq.mpr (RatFunc.algEquivOfTranscendental_X t ht).symm
  let ψ := RatFunc.algEquivOfTranscendental s hs
  refine ⟨((KA⟮s⟯).val.comp ψ.toAlgHom).comp e.symm.toAlgHom, ?_⟩
  change (ψ (e.symm t) : LS) = s
  rw [he]
  exact RatFunc.algEquivOfTranscendental_X s hs

private theorem conjTrans (σ : E →ₐ[KA] LS) (τ : KA ≃ₐ[ℚ] KA) (ht : Transcendental KA t) :
    Transcendental KA (conjugate τ (σ t)) := by
  have hs : Transcendental KA (σ t) := by
    apply transcendental_iff_injective.mpr
    intro p q he
    rw [aeval_algHom_apply, aeval_algHom_apply] at he
    exact transcendental_iff_injective.mp ht (σ.injective he)
  apply transcendentalIffRange.mpr
  rintro ⟨x,hx⟩
  apply transcendentalIffRange.mp hs
  refine ⟨τ.symm x, (conjugate τ).injective ?_⟩
  rw [conjugate_const, τ.apply_symm_apply, hx]

omit [Algebra KA E] in
private theorem integer_eval (ρ : E →+* LS) (p : ℤ[X]) :
    ρ (aeval t p) = aeval (ρ t) p := by
  rw [aeval_def, aeval_def, hom_eval₂, show ρ.comp (algebraMap ℤ E) =
    algebraMap ℤ LS from Subsingleton.elim _ _]

private theorem sameCoord (ρ : E →+* LS) (φ : E →ₐ[KA] LS) (ht : Transcendental KA t)
    (h : φ t = ρ t) {w u : ℤ[X]} {b : E} (hw : w ≠ 0)
    (he : b * aeval t w = aeval t u) : φ b = ρ b := by
  have hne : aeval t w ≠ 0 := by
    rw [aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ KA E).symm]
    exact fun hz => hw <| Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective ℤ KA) <|
      transcendental_iff_injective.mp ht <| hz.trans (by rw [Polynomial.map_zero,map_zero])
  have hx (p : ℤ[X]) : φ (aeval t p) = ρ (aeval t p) := by
    change φ.toRingHom (aeval t p) = _
    rw [integer_eval, integer_eval, show φ.toRingHom t = ρ t from h]
  apply mul_right_cancel₀ (show ρ (aeval t w) ≠ 0 from (map_ne_zero_iff _ ρ.injective).mpr hne)
  rw [← _root_.map_mul, he, ← hx, ← hx, ← _root_.map_mul, he]

theorem PrimitiveMap.fixed (h : PrimitiveMap W U V t v)
    (ht : Transcendental KA t) (htop : KA⟮t⟯ = ⊤) (hgen : KA⟮v 0,v 1⟯ = ⊤)
    (σ : E →ₐ[KA] LS) (τ : KA ≃ₐ[ℚ] KA)
    (hfix : ∀ i, conjugate τ (σ (v i)) = σ (v i)) :
    conjugate τ (σ t) = σ t := by
  let ρ := (conjugate τ).toRingHom.comp σ.toRingHom
  obtain ⟨φ, hφ⟩ := substitute ht htop (conjTrans σ τ ht)
  have he : φ t = σ t := by
    have h₀ := (sameCoord ρ φ ht hφ h.nonzero h.fst).trans (hfix 0)
    have h₁ := (sameCoord ρ φ ht hφ h.nonzero h.snd).trans (hfix 1)
    have mem : t ∈ KA⟮v 0,v 1⟯ := by rw [hgen]; trivial
    apply adjoin_induction KA (motive := fun z _ => φ z = σ z) _ _ _ _ _ mem
    · rintro _ (rfl|rfl)
      · exact h₀
      · exact h₁
    · intro b; rw [φ.commutes, σ.commutes]
    · intro a b _ _ ha hb; rw [map_add,map_add,ha,hb]
    · intro a _ ha; rw [map_inv₀,map_inv₀,ha]
    · intro a b _ _ ha hb; rw [_root_.map_mul,_root_.map_mul,ha,hb]
  exact hφ.symm.trans he

end Buchi.S3.Param
