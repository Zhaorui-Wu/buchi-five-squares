import SpecializeSamples
import SpecializePlane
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

/-- The radical window reduction starting with the integer plane equation.
The only abscissa and ordinate height inputs are on the original coefficients,
the norm polynomials, and the constants in the marked affine changes.
No sample heights or hypotheses on the discriminant at samples occur. -/
theorem windowFromPlane (mit : MordellPlaneCurves.Statement) {H ξ : ℕ}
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
    (hx : x = algebraMap Z Ω (algebraMap R Z a))
    {r : R} (hR : K⟮a,r⟯ = ⊤) {A : ℤ} (hA : A ≠ 0)
    (ι : Ω →+* LaurentSeries K)
    (hι : ∀ a : K, ι (algebraMap K Ω a) = HahnSeries.C a)
    {s : PowerSeries ℚ} (hs : ι x = rationalGerm s)
    {E I' : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [Fintype I'] (b : Basis I' ℚ E) (e : E →ₐ[ℚ] K)
    (hEdeg : finrank ℚ E ≤ Nat.factorial (24 * B))
    {m : ℕ} (hm : m ≤ B) (hm' : 0 < m) (q : Fin m → Polynomial ℤ)
    (hp : ∀ j, (q j).natDegree ≤ m - j.val)
    (he : (A:R) * r ^ m + ∑ j : Fin m, Polynomial.aeval a (q j) * r ^ j.val = 0)
    (hA' : |(A:ℝ)| ≤ Real.exp (L (Real.log H)))
    (hc : ∀ j i, |((q j).coeff i:ℝ)| ≤ Real.exp (L (Real.log H)))
    (hq : ∀ j, (D j).q.valuationIdentity a < 0)
    (ρ : Option (J ⊕ Γ) → (E →ₐ[ℚ] K) → Option (J ⊕ Γ)) (hρ : ∀ j, ρ j e = j)
    (w : Option (J ⊕ Γ) → PowerSeries E)
    (hw : ∀ j τ, ι (planeSources ((A:R)*r) v (fun g => σ g η) (ρ j τ)) = conjugateGerm τ (w j))
    (hJ : Fintype.card J ≤ 24 * B)
    (hb : ∀ ψ : E →+* ℂ, ∀ j, ‖ψ (b j)‖ ≤ Real.exp (24 * (B:ℝ)^83 * L (Real.log H)))
    (hint : ∀ j, IsIntegral ℤ (b j))
    (hmark : ∀ j, NF.MarkedNorm a (D j) (L (Real.log H)))
    (hξ : s.constantCoeff = ξ) (hH : H ≤ ξ) : H < tower 216 := by
  subst x
  have hp' := NF.scaledDegrees (A := A) q hp
  have he' := NF.scaledRelation q hm' he
  have hc' := NF.scaledCoefficients q hm (lambda_one (Real.log_natCast_nonneg H)) hA' hc
  obtain ⟨ha,hsmall⟩ := NF.sampleBounds (Z := Z) (Ω := Ω) (H := H) D
    (NF.scaledPlane A q) hm hp' he' hc' hmark
  exact windowFromRadicals mit D v hg hv hE d hd i hη σ hX hlist hσ rfl
    (NF.scaledGeneration hA hR) ι hι hs b e hEdeg hm (NF.scaledPlane A q) hp' he' hq
    ρ hρ w hw hJ hb hint ha hsmall hξ hH

#print axioms windowFromPlane
end
end Buchi.S4.Window
