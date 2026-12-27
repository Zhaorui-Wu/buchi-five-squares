import MordellReturnGerm
import BranchDegree
import MakeMark

open AlgebraicFunctionFields.V Module IntermediateField
open MordellPlaneCurves.Arithmetic.PlaneModel

namespace Buchi.S4.Window
noncomputable section

variable {k F E : Type} [Field k] [IsAlgClosed k] [CharZero k]
  [Field F] [Algebra k F] [submoduleInProof_4 k F]
  [Field E] [Algebra k E] [submoduleInProof_4 k E]
  [Algebra F E] [IsScalarTower k F E]

/-- The same pole set, with potentially different conjugate labels.
Index each selection by the retained places. This indexing imposes
no order on the product and allows a different label at every place. -/
theorem parityOfProducts {J I : Type} [Fintype I]
    (D : J → Mark k F) (v : J → E)
    (hv : ∀ j, v j ^ 2 = algebraMap F E (D j).first)
    (he : ∀ Q, (inclusion k F E).e Q = 1)
    (d d' : I → J) (same : ∀ i, (D (d' i)).q = (D (d i)).q)
    (Q : valuationSubringInProof k E) :
    Q.valuationIdentity (∏ i, (v (d' i) - algebraMap k E (D (d' i)).a)) % 2 =
    Q.valuationIdentity (∏ i, (v (d i) - algebraMap k E (D (d i)).a)) % 2 := by
  rw [valProd _ _ (fun j => ((D (d' j)).factors_ne (hv (d' j))).1),
    valProd _ _ (fun j => ((D (d j)).factors_ne (hv (d j))).1)]
  apply Int.modEq_iff_dvd.mpr
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  apply Int.modEq_iff_dvd.mp
  obtain ⟨h₁, h₀⟩ := (D (d i)).parity (hv (d i)) Q (he Q)
  obtain ⟨h₁', h₀'⟩ := (D (d' i)).parity (hv (d' i)) Q (he Q)
  rw [same] at h₁' h₀'
  by_cases h : (inclusion k F E).finrankBound Q = (D (d i)).q
  · exact (h₁' h).trans (h₁ h).symm
  · exact (h₀' h).trans (h₀ h).symm

/-- A conjugate product can be put back in the order of the original
marked places even if the conjugate labels chosen over each place differ.
Only the action on the second radicands is needed, not a choice of signs. -/
theorem conjugateProducts {E X J I Q : Type} [Field E] [Field X] [Algebra E X]
    [Fintype I] (q : J → Q) (z : J → E) (d : I → J)
    {η : X} (hη : η ^ 2 = algebraMap E X (∏ i, z (d i)))
    (σ : X ≃+* X) (j : I → J) (e : Equiv.Perm I)
    (he : ∀ i, q (j i) = q (d (e i)))
    (hz : ∀ i, σ (algebraMap E X (z (d i))) = algebraMap E X (z (j i))) :
    ∃ d' : I → J, (∀ i, q (d' i) = q (d i)) ∧
      σ η ^ 2 = algebraMap E X (∏ i, z (d' i)) := by
  refine ⟨j ∘ e.symm, fun i => ?_, ?_⟩
  · simpa using he (e.symm i)
  · rw [← map_pow, hη, map_prod, map_prod]
    simp_rw [hz]
    rw [map_prod]
    exact (Equiv.prod_comp e.symm (fun i => algebraMap E X (z (j i)))).symm

variable {X : Type} [Field X] [Algebra k X] [submoduleInProof_4 k X]
  [Algebra E X] [IsScalarTower k E X]

/-- The entire geometric compositum. No bound on the number of labels,
products, extension degrees, or radical layers is required. -/
theorem familyGeometry {I J Γ : Type} [Fintype I] (D : J → Mark k F)
    (v : J → E) (hg : genusImpl k F = 1) (hv : ∀ j, v j ^ 2 = algebraMap F E (D j).first)
    (hE : IntermediateField.adjoin F (Set.range v) = ⊤)
    (d : I → J) (hd : Function.Injective (fun i => (D (d i)).q)) (i : I)
    {η : X} (hη : η ^ 2 = algebraMap E X (∏ j, (v (d j) - algebraMap k E (D (d j)).a)))
    (σ : Γ → X ≃+* X)
    (hX : IntermediateField.adjoin E (Set.range fun g => σ g η) = ⊤)
    (hσ : ∀ g, ∃ (j : I → J) (e : Equiv.Perm I), ∀ l,
      (D (j l)).q = (D (d (e l))).q ∧
      σ g (algebraMap E X (v (d l) - algebraMap k E (D (d l)).a)) =
        algebraMap E X (v (j l) - algebraMap k E (D (j l)).a)) :
    2 ≤ genusImpl k X ∧ (inclusion k F E).asIdealEqP ≤ 4 ∧
      (inclusion k E X).asIdealEqP ≤ 8 := by
  obtain ⟨hgE, he⟩ := firstFamily D v hg hv hE
  obtain ⟨q⟩ : Nonempty (valuationSubringInProof k E) := inferInstance
  obtain ⟨model, _⟩ := existsMark hgE q
  let z : J → E := fun j => v j - algebraMap k E (D j).a
  let f := ∏ j, z (d j)
  have hf : f ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => ((D (d l)).factors_ne (hv (d l))).1
  have hs : ∀ t ∈ Set.range (fun g => σ g η),
      ∃ r : E, t ^ 2 = algebraMap E X r ∧ ∀ P : valuationSubringInProof k E,
        P.valuationIdentity r % 2 = P.valuationIdentity f % 2 := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨j, e, hp⟩ := hσ g
    obtain ⟨d', same, hh⟩ := conjugateProducts (fun i => (D i).q) z d hη (σ g) j e
      (fun i => (hp i).1) (fun i => (hp i).2)
    exact ⟨_, hh, parityOfProducts D v hv he d d' same⟩
  refine ⟨familyGenus D v hg hv hE d hd i hη _ hX ?_,
    firstRank D v hg hv hE (d i), secondRank model hgE hη hf _ hX hs⟩
  intro t ht
  obtain ⟨r, hr, _⟩ := hs t ht
  exact ⟨r, hr⟩

section

/-- A label map reflecting equality of places induces a permutation
on a complete list of distinct places. -/
theorem permOfMarks {I J Q : Type} [Fintype I] (q : J → Q)
    (d : I → J) (hd : Function.Injective (fun i => q (d i)))
    (hc : ∀ j, ∃ i, q (d i) = q j) (τ : J → J)
    (hτ : ∀ j j', q (τ j) = q (τ j') → q j = q j') :
    ∃ e : Equiv.Perm I, ∀ i, q (τ (d i)) = q (d (e i)) := by
  choose r hr using hc
  let f : I → I := fun i => r (τ (d i))
  have hf : Function.Injective f := by
    intro i j h
    apply hd
    apply hτ
    exact (hr _).symm.trans ((congrArg (fun l => q (d l)) h).trans (hr _))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun i => (hr _).symm⟩

variable {R Z Ω : Type}
  [Field R] [Algebra AlgebraicNumbers R] [submoduleInProof_4 AlgebraicNumbers R]
  [Field Z] [Algebra AlgebraicNumbers Z] [submoduleInProof_4 AlgebraicNumbers Z]
  [Field Ω] [Algebra AlgebraicNumbers Ω] [submoduleInProof_4 AlgebraicNumbers Ω]
  [Algebra R Z] [IsScalarTower AlgebraicNumbers R Z]
  [Algebra Z Ω] [IsScalarTower AlgebraicNumbers Z Ω]

open MvPolynomial

/-- The entire conjugate family to the numerical conclusion, with explicit
remaining plane-model, coefficient and expansion hypotheses. -/
theorem familyWindow (mit : MordellPlaneCurves.Statement) {H ξ : ℕ}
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
    {G : MvPolynomial (Fin 2) ℤ} {a : R} {x y : Ω}
    (ha : Transcendental AlgebraicNumbers a) (hrank : finrank AlgebraicNumbers⟮a⟯ R ≤ B)
    (hx : x = algebraMap Z Ω (algebraMap R Z a))
    (hpole : y ∈ pImpl (natDegreeBound AlgebraicNumbers x)⁻)
    (hgen : AlgebraicNumbers⟮x, y⟯ = ⊤)
    (hi : Irreducible (map (algebraMap ℤ AlgebraicNumbers) G))
    (hr : aeval ![x,y] (map (algebraMap ℤ AlgebraicNumbers) G) = 0)
    (ι : Ω →+* LaurentSeries AlgebraicNumbers) {s t : PowerSeries ℚ}
    (hs : ι x = rationalGerm s) (ht : ι y = rationalGerm t)
    (hc : coeffLogSup G ≤ (B : ℝ) ^ 93 * L (Real.log H))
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
  exact germWindow mit hg' htr hpole hb hgen hi hr ι hs ht hc hξ hH

#print axioms familyWindow
end
end
end Buchi.S4.Window
