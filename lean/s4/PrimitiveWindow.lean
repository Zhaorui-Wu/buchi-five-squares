import PrimitiveGerm
import PrimitiveSources
import PrimitiveSelect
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

/-- The selected second coordinate is constructed, not postulated. It
is a sum of fewer than [Ω : K(x)] weighted traces of the original
ordinate and radicals, with all integer multipliers at most [Ω : K(x)]. -/
theorem windowFromTraces (mit : MordellPlaneCurves.Statement) {H ξ : ℕ}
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
    {a : R} {x : Ω}
    (ha : Transcendental AlgebraicNumbers a) (hrank : finrank AlgebraicNumbers⟮a⟯ R ≤ B)
    (hx : x = algebraMap Z Ω (algebraMap R Z a))
    {r : R} (hR : K⟮a,r⟯ = ⊤)
    (ι : Ω →+* LaurentSeries K)
    (hι : ∀ a : K, ι (algebraMap K Ω a) = HahnSeries.C a)
    {s : PowerSeries ℚ} (hs : ι x = rationalGerm s)
    {E I' : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (b : Basis I' ℚ E) (e : E →ₐ[ℚ] K)
    (u : Option (J ⊕ Γ) → (E →ₐ[ℚ] K) → Ω)
    (hu : ∀ j, u j e = planeSources r v (fun g => σ g η) j)
    (huPole : ∀ j τ, u j τ ∈ pImpl (natDegreeBound K x)⁻)
    (w : Option (J ⊕ Γ) → PowerSeries E)
    (hw : ∀ j τ, ι (u j τ) = conjugateGerm τ (w j))
    (hbudget : FamilyRows x (weightedTrace b id u) (L (Real.log H)))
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
  have hsrc := planeSourcesGenerate hR hE hX
    (x := algebraMap Z Ω (algebraMap R Z a)) rfl
  have hg₀ := traceGenerates b id Function.injective_id u
    (algebraMap Z Ω (algebraMap R Z a)) e (by
      rw [show (fun j => u j e) = planeSources r v (fun g => σ g η) from funext hu]
      exact hsrc)
  obtain ⟨y,t,hgen,hpole,ht,hrows⟩ := selectCoordinate htr hb (weightedTrace b id u) hg₀
    (tracePoles b u huPole) ι (fun p => traceSeries (w p.1) (b p.2)) (traceGerm ι hι b u w hw)
    (lambda_one (Real.log_natCast_nonneg H)) hbudget
  obtain ⟨G, hi, hr⟩ := descendRelation htr hpole ι hι hs ht
  refine sampledGerm mit hg' htr hpole hb hgen hi hr ι hs ht ?_ hξ hH
  intro n P hP hxP
  exact rawBudget (lambda_one (Real.log_natCast_nonneg H)) hb (hrows P hP hxP)

#print axioms windowFromTraces
end
end Buchi.S4.Window
