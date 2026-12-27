import WindowDescent
import WindowRaw
open AlgebraicFunctionFields.V Module IntermediateField MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel

namespace Buchi.S4.Window
noncomputable section

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
local notation "K" => AlgebraicNumbers

variable [submoduleInProof_4 K Ω]
variable {R Z : Type}
  [Field R] [Algebra AlgebraicNumbers R] [submoduleInProof_4 AlgebraicNumbers R]
  [Field Z] [Algebra AlgebraicNumbers Z] [submoduleInProof_4 AlgebraicNumbers Z]
  [Algebra R Z] [IsScalarTower AlgebraicNumbers R Z]
  [Algebra Z Ω] [IsScalarTower AlgebraicNumbers Z Ω]

open MvPolynomial

/-- Geometric input and sample ordinate estimates suffice. All subsequent
    degrees, elimination of the unknown plane equation, height estimates
    and application of the stated effective Mordell bound are internal. -/
theorem windowFromSamples (mit : MordellPlaneCurves.Statement) {H ξ : ℕ}
    {I J Γ : Type} [Fintype I] (D : J → Mark AlgebraicNumbers R)
    (v : J → Z) (hg : genusImpl AlgebraicNumbers R = 1) (hv : ∀ j, v j ^ 2 = algebraMap R Z (D j).first)
    (hE : IntermediateField.adjoin R (Set.range v) = ⊤)
    (d : I → J) (hd : Function.Injective (fun i => (D (d i)).q)) (i : I)
    {η : Ω} (hη : η ^ 2 = algebraMap Z Ω (∏ j, (v (d j) - algebraMap AlgebraicNumbers Z (D (d j)).a)))
    (σ : Γ → Ω ≃+* Ω)
    (hX : IntermediateField.adjoin Z (Set.range fun g => σ g η) = ⊤)
    (hlist : ∀ j, ∃ l, (D (d l)).q = (D j).q)
    (hσ : ∀ g, ∃ τ : J → J,
      (∀ j j', (D (τ j)).q = (D (τ j')).q → (D j).q = (D j').q) ∧
      ∀ j, σ g (algebraMap Z Ω (v j - algebraMap AlgebraicNumbers Z (D j).a)) =
        algebraMap Z Ω (v (τ j) - algebraMap AlgebraicNumbers Z (D (τ j)).a))
    {a : R} {x y : Ω}
    (ha : Transcendental AlgebraicNumbers a) (hrank : finrank AlgebraicNumbers⟮a⟯ R ≤ B)
    (hx : x = algebraMap Z Ω (algebraMap R Z a))
    (hpole : y ∈ pImpl (natDegreeBound AlgebraicNumbers x)⁻)
    (hgen : AlgebraicNumbers⟮x, y⟯ = ⊤)
    (ι : Ω →+* LaurentSeries AlgebraicNumbers)
    (hι : ∀ a : AlgebraicNumbers, ι (algebraMap AlgebraicNumbers Ω a) = HahnSeries.C a)
    {s t : PowerSeries ℚ}
    (hs : ι x = rationalGerm s) (ht : ι y = rationalGerm t)
    (hrows : let n := finrank AlgebraicNumbers⟮x⟯ Ω
      ∀ P : Fin (n^2+1) → valuationSubringInProof AlgebraicNumbers Ω, Function.Injective P →
      (∀ i, (natDegreeBound AlgebraicNumbers x)⁻ (P i) = 0 ∧ (P i).ev x = (i.val:AlgebraicNumbers)) →
      RawBudget (fun i => (P i).ev y) ((B:ℝ)^86 * L (Real.log H)))
    (hξ : s.constantCoeff = ξ) (hH : H ≤ ξ) : H < tower 216 := by
  subst x
  obtain ⟨hg',h₁,h₂⟩ := familyGeometry D v hg hv hE d hd i hη σ hX (by
    intro g
    obtain ⟨τ, hτ, hm⟩ := hσ g
    obtain ⟨e, he⟩ := permOfMarks (fun j => (D j).q) d hd hlist τ hτ
    exact ⟨τ ∘ d, e, fun j => ⟨he j, hm (d j)⟩⟩)
  have htr := transcendentalInProof_54 (inclusion AlgebraicNumbers Z Ω)
    (transcendentalInProof_54 (inclusion AlgebraicNumbers R Z) ha)
  have hb := liftRank (liftRank hrank h₁) h₂
  rw [show B * 4 * 8 = 32 * B by ring] at hb
  obtain ⟨G, hi, hr⟩ := descendRelation htr hpole ι hι hs ht
  refine sampledGerm mit hg' htr hpole hb hgen hi hr ι hs ht ?_ hξ hH
  intro n P hP hxP
  exact rawBudget (lambda_one (Real.log_natCast_nonneg H)) hb (hrows P hP hxP)

#print axioms windowFromSamples
end
end Buchi.S4.Window
