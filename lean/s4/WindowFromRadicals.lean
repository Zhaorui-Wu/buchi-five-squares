import WindowFromSources
import PrimitiveRank
import PrimitiveResidues
import PrimitiveRows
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

/-- Only the old ordinate, the marked abscissae and the nonzero
marked constants still require individual sample height estimates.
No heights are assumed on the roots, products, traces, new ordinate
or plane equation. The common number field is constructed internally. -/
theorem windowFromRadicals (mit : MordellPlaneCurves.Statement) {H ξ : ℕ}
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
    {r : R} (hR : K⟮a,r⟯ = ⊤)
    (ι : Ω →+* LaurentSeries K)
    (hι : ∀ a : K, ι (algebraMap K Ω a) = HahnSeries.C a)
    {s : PowerSeries ℚ} (hs : ι x = rationalGerm s)
    {E I' : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [Fintype I'] (b : Basis I' ℚ E) (e : E →ₐ[ℚ] K)
    (hEdeg : finrank ℚ E ≤ Nat.factorial (24 * B))
    {m : ℕ} (hm : m ≤ B) (p : Fin m → Polynomial K) (hp : ∀ j, (p j).natDegree ≤ m - j.val)
    (he : r ^ m + ∑ j : Fin m, Polynomial.aeval a (p j) * r ^ j.val = 0)
    (hq : ∀ j, (D j).q.valuationIdentity a < 0)
    (ρ : Option (J ⊕ Γ) → (E →ₐ[ℚ] K) → Option (J ⊕ Γ)) (hρ : ∀ j, ρ j e = j)
    (w : Option (J ⊕ Γ) → PowerSeries E)
    (hw : ∀ j τ, ι (planeSources r v (fun g => σ g η) (ρ j τ)) = conjugateGerm τ (w j))
    (hJ : Fintype.card J ≤ 24 * B)
    (hb : ∀ ψ : E →+* ℂ, ∀ j, ‖ψ (b j)‖ ≤ Real.exp (24 * (B:ℝ)^83 * L (Real.log H)))
    (hint : ∀ j, IsIntegral ℤ (b j))
    (ha : ∀ j, NF.scalarBound (D j).a ((B:ℝ)^73 * L (Real.log H)))
    (hsmall : ∀ (P : valuationSubringInProof K Ω) (t : ℕ), t ≤ (32 * B)^2 →
      (natDegreeBound K x)⁻ P = 0 → P.ev x = (t:K) →
      NF.scalarBound (P.ev (algebraMap Z Ω (algebraMap R Z r))) ((B:ℝ)^73 * L (Real.log H)) ∧
      ∀ j, NF.scalarBound (P.ev (algebraMap Z Ω (algebraMap R Z (D j).x)))
        ((B:ℝ)^73 * L (Real.log H)))
    (hξ : s.constantCoeff = ξ) (hH : H ≤ ξ) : H < tower 216 := by
  subst x
  have ht := poleTranscendental _ (hq (d i))
  have hrank := (monicRank p he hR).trans hm
  refine windowFromSources mit D v hg hv hE d hd i hη σ hX hlist hσ ht hrank rfl hR ι hι hs
    b e hEdeg p hp he hq ρ hρ w hw ?_ hξ hH
  have hsrc := planeSourcesPoles D v hv d hd hη σ hσ hq (monicPoles p hp he)
  obtain ⟨_,h₁,h₂⟩ := familyGeometry D v hg hv hE d hd i hη σ hX (by
    intro g
    obtain ⟨τ, hτ, hm⟩ := hσ g
    obtain ⟨e, he⟩ := permOfMarks (fun j => (D j).q) d hd hlist τ hτ
    exact ⟨τ ∘ d, e, fun j => ⟨he j, hm (d j)⟩⟩)
  have hn := liftRank (liftRank hrank h₁) h₂
  rw [show B * 4 * 8 = 32 * B by ring] at hn
  let n := finrank K⟮algebraMap Z Ω (algebraMap R Z a)⟯ Ω
  intro P _ hP
  have hvu (t) := residueSources D v hv d hd hη σ hσ (P t)
    (sampleRegular hsrc (P t) (hP t).1)
  have hsmall' (t : Fin (n^2+1)) := hsmall (P t) t.val
    ((Nat.le_of_lt_succ t.isLt).trans (Nat.pow_le_pow_left hn 2)) (hP t).1 (hP t).2
  let r' := fun t => (P t).ev (algebraMap Z Ω (algebraMap R Z r))
  let x' := fun j t => (P t).ev (algebraMap Z Ω (algebraMap R Z (D j).x))
  let v' := fun j t => (P t).ev (algebraMap Z Ω (v j))
  let u' := fun g t => (P t).ev (σ g η)
  have hrows := NF.radicalRows b r' (fun j => (D j).a) x' v' u'
    (fun t => (hvu t).1) (fun t => (hvu t).2)
    (lambda_one (Real.log_natCast_nonneg H)) hJ hb hint
    (fun t => (hsmall' t).1) ha (fun t => (hsmall' t).2)
  convert hrows using 1
  funext p t
  rcases p with ⟨(_ | (j | g)),_⟩ <;> rfl

#print axioms windowFromRadicals
end
end Buchi.S4.Window
