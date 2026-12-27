import PointedSeries

open Module PowerSeries Buchi.S4.Window
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers

variable {T E : Type} [Field E] [Algebra ℚ E]

def SeriesStable (w : T → PowerSeries AA) : Prop :=
  ∀ σ : AA ≃ₐ[ℚ] AA, ∀ j, ∃ i, w i = PowerSeries.map σ.toRingEquiv.toRingHom (w j)

/-- Any two embeddings differ by an automorphism of the algebraic
    closure, even if the field E is not normal. -/
theorem series_extend (e τ : E →ₐ[ℚ] AA) :
    ∃ σ : AA ≃ₐ[ℚ] AA, ∀ x : E, σ (e x) = τ x := by
  let φ : e.fieldRange ≃ₐ[ℚ] τ.fieldRange :=
    e.equivFieldRange.symm.trans τ.equivFieldRange
  refine ⟨φ.liftNormal AA,fun x => ?_⟩
  have h := φ.liftNormal_commutes AA (e.equivFieldRange x)
  rw [show φ (e.equivFieldRange x) = τ.equivFieldRange x by simp [φ]] at h
  exact h

theorem SeriesStable.family {w : T → PowerSeries AA} (hs : SeriesStable w)
    (e : E →ₐ[ℚ] AA) (hc : ∀ j n, coeff n (w j) ∈ Set.range e) :
    ∃ (ρ : T → (E →ₐ[ℚ] AA) → T) (W : T → PowerSeries E),
      (∀ j, ρ j e = j) ∧ ∀ j τ, w (ρ j τ) = PowerSeries.map τ.toRingHom (W j) := by
  classical
  choose c h using (show ∀ j n, ∃ x, e x = coeff n (w j) from hc)
  let W := fun j => PowerSeries.mk (c j)
  have spec (j) (τ : E →ₐ[ℚ] AA) :
      ∃ i, (τ = e → i = j) ∧ w i = PowerSeries.map τ.toRingHom (W j) := by
    by_cases he : τ = e
    · subst τ
      refine ⟨j,fun _ => rfl,?_⟩
      ext n
      rw [coeff_map,show W j = PowerSeries.mk (c j) by rfl,coeff_mk]
      exact (h j n).symm
    obtain ⟨σ,hσ⟩ := series_extend e τ
    obtain ⟨i,hi⟩ := hs σ j
    refine ⟨i,fun h => (he h).elim,?_⟩
    rw [hi]
    ext n
    rw [coeff_map,coeff_map,show W j = PowerSeries.mk (c j) by rfl,coeff_mk,← h j n]
    exact hσ _
  choose ρ hρ hW using spec
  exact ⟨ρ,W,fun j => hρ j e rfl,hW⟩

theorem RadicalDescent.of_coefficients (w : T → PowerSeries AA) (l : ℝ)
    (E : Type) [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    {I : Type} [Fintype I] (b : Basis I ℚ E) (e : E →ₐ[ℚ] AA)
    (hd : finrank ℚ E ≤ Nat.factorial (24*B))
    (hb : ∀ ψ : E →+* ℂ, ∀ j, ‖ψ (b j)‖ ≤ Real.exp (24*(B:ℝ)^83*l))
    (hi : ∀ j, IsIntegral ℤ (b j))
    (hc : ∀ j n, coeff n (w j) ∈ Set.range e) (hs : SeriesStable w) :
    RadicalDescent w l := by
  obtain ⟨ρ,W,hρ,hW⟩ := hs.family e hc
  refine ⟨E,inferInstance,inferInstance,inferInstance,I,inferInstance,b,e,ρ,W,?_⟩
  exact ⟨hd,hb,hi,hρ,hW⟩

#print axioms RadicalDescent.of_coefficients

end
end Buchi.S4
