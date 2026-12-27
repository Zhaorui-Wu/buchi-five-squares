import PrimitiveValues
import PrimitiveProducts
import PrimitiveMonic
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

/-- End-to-end bound from the original monic model and the conjugate
source functions. Pole estimates for every radical, rational tracing,
small-integer primitive choice, sample height transfer and application
of the plane-curve bound are all internal. -/
theorem windowFromSources (mit : MordellPlaneCurves.Statement) {H ξ : ℕ}
    {I J Γ : Type} [Fintype I] [Fintype J] [Fintype Γ] (D : J → Mark AlgebraicNumbers R)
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
    [Fintype I'] (b : Basis I' ℚ E) (e : E →ₐ[ℚ] K)
    (hEdeg : finrank ℚ E ≤ Nat.factorial (24 * B))
    {m : ℕ} (p : Fin m → Polynomial K) (hp : ∀ j, (p j).natDegree ≤ m - j.val)
    (he : r ^ m + ∑ j : Fin m, Polynomial.aeval a (p j) * r ^ j.val = 0)
    (hq : ∀ j, (D j).q.valuationIdentity a < 0)
    (ρ : Option (J ⊕ Γ) → (E →ₐ[ℚ] K) → Option (J ⊕ Γ)) (hρ : ∀ j, ρ j e = j)
    (w : Option (J ⊕ Γ) → PowerSeries E)
    (hw : ∀ j τ, ι (planeSources r v (fun g => σ g η) (ρ j τ)) = conjugateGerm τ (w j))
    (hbudget : SourceRows x (planeSources r v (fun g => σ g η)) b (L (Real.log H)))
    (hξ : s.constantCoeff = ξ) (hH : H ≤ ξ) : H < tower 216 := by
  subst x
  let src := planeSources r v (fun g => σ g η)
  have hsrc := planeSourcesPoles D v hv d hd hη σ hσ hq (monicPoles p hp he)
  have hlog : Real.log (finrank ℚ E : ℝ) ≤ (B:ℝ)^4 := by
    have hpos : 0 < finrank ℚ E := Module.finrank_pos
    refine (Real.log_le_log (by exact_mod_cast hpos)
      (by exact_mod_cast hEdeg : (finrank ℚ E : ℝ) ≤ Nat.factorial (24 * B))).trans
      ((logFactorial _).trans ?_)
    exact_mod_cast (by decide +kernel : (24 * B)^2 ≤ B^4)
  exact windowFromTraces mit D v hg hv hE d hd i hη σ hX hlist hσ ha hrank rfl hR
    ι hι hs b e (fun j τ => src (ρ j τ)) (fun j => congrArg src (hρ j))
    (fun j τ => hsrc (ρ j τ)) w hw
    (sourceBudget src b ρ hsrc (lambda_one (Real.log_natCast_nonneg H)) hlog hbudget) hξ hH

#print axioms windowFromSources
end
end Buchi.S4.Window
