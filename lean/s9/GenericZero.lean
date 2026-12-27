import FirstPlane

open Polynomial
namespace Buchi.S9
noncomputable section

variable {k E : Type} [Field k] [Field E]

/-- Evaluate the first vector and the second base coordinate, leaving the
    positive second slots as the affine unknowns. -/
def affineRows (p : ℕ) [Fact p.Prime] (f : MvPolynomial (Increments 21) k)
    (r : (Slots k 21)[X] →+* E) (a : Increments 21 →₀ ℕ) :=
  MvPolynomial.map r ((pairShift k 21 p f).coeff a)

/-- If no finite list generates the unit ideal, the entire charged family
    has a common zero over the algebraic closure of the generic field. -/
theorem generic_zero (p : ℕ) [Fact p.Prime] (f : MvPolynomial (Increments 21) k)
    (r : (Slots k 21)[X] →+* E) (z : ℕ)
    (h : ¬ (∃ (J : Type) (_ : Fintype J) (α : J → Increments 21 →₀ ℕ),
      (∀ j, wt p (α j) ≤ z*p^21) ∧
      Ideal.span (Set.range (fun j => affineRows p f r (α j))) = ⊤)) :
    ∃ y : Fin 21 → AlgebraicClosure E, ∀ a : Increments 21 →₀ ℕ, wt p a ≤ z*p^21 →
      MvPolynomial.eval₂Hom (algebraMap E (AlgebraicClosure E)) y (affineRows p f r a) = 0 := by
  classical
  let S := {q | ∃ a : Increments 21 →₀ ℕ, wt p a ≤ z*p^21 ∧ affineRows p f r a = q}
  have hn : Ideal.span S ≠ ⊤ := by
    intro he
    obtain ⟨s, hs, ht⟩ := (Ideal.span_eq_top_iff_finite S).mp he
    choose α hα hval using fun j : s => hs j.property
    apply h
    refine ⟨s, inferInstance, α, hα, top_unique ?_⟩
    rw [← ht]
    exact Ideal.span_mono fun q hq => ⟨⟨q,hq⟩, hval ⟨q,hq⟩⟩
  obtain ⟨I, hI, hsub⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨y, rfl⟩ :=
    MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure E) hI
  refine ⟨y, fun a ha => ?_⟩
  exact (MvPolynomial.mem_vanishingIdeal_singleton_iff y _).mp
    (hsub (Ideal.subset_span ⟨a,ha,rfl⟩))

private theorem fraction_on_prime {R : Type} [CommRing R] (F : R) (hf : Prime F) :
    ∃ (E : Type) (_ : Field E) (r : R →+* E),
      (∀ a, r a = 0 ↔ F ∣ a) ∧
      (∀ e : E, ∃ a b, r b ≠ 0 ∧ e = r a / r b) := by
  let I : Ideal R := Ideal.span {F}
  have : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hf
  let A := R ⧸ I
  let q := Ideal.Quotient.mk I
  let η := algebraMap A (FractionRing A)
  refine ⟨FractionRing A, inferInstance, η.comp q, ?_, ?_⟩
  · intro a
    rw [RingHom.comp_apply, map_eq_zero_iff η (IsFractionRing.injective A _)]
    exact Ideal.Quotient.eq_zero_iff_dvd _ _
  · intro e
    obtain ⟨u,v,hv,he⟩ := IsFractionRing.div_surjective A e
    obtain ⟨a,rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) u
    obtain ⟨b,rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) v
    have hden : algebraMap A (FractionRing A) (q b) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hv
    exact ⟨a,b,hden,he.symm⟩

/-- The generic coefficient field is exactly the fraction field on the
    prime hypersurface, with the first positive slots adjoined freely. -/
theorem generic_base (F : k[X][X]) (hf : Prime F) :
    ∃ (E : Type) (_ : Field E) (r : (Slots k 21)[X] →+* E),
      (∀ a, r a = 0 ↔ F.map MvPolynomial.C ∣ a) ∧
      (∀ e : E, ∃ a b, r b ≠ 0 ∧ e = r a / r b) :=
  fraction_on_prime (R := (Slots k 21)[X]) (F.map MvPolynomial.C) (prime_free 21 F hf)

#print axioms generic_zero
#print axioms generic_base
end
end Buchi.S9
