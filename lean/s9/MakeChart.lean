import BoxPole

open MvPolynomial
namespace Buchi.S9.Reduction.System
noncomputable section
universe u v
variable {σ : Type u} {k : Type v} [Field k]

/-- Specialize only S at the given generic point. The other coordinates
    remain independent, even when L itself also contains their values. -/
theorem chart_of_generic {L : Type*} [Field L] (H : MvPolynomial σ k) (S : Set σ)
    (hs : H ∈ supported k S) (g : MvPolynomial σ k →+* L)
    (hg : ∀ f, g f = 0 ↔ H ∣ f) :
    ∃ φ : MvPolynomial σ k →+* MvPolynomial (↥(Sᶜ)) L, Chart H S φ ∧
      (∀ j : ↥(Sᶜ), φ (X j.val) = X j) ∧
      (∀ f ∈ supported k S, φ f = C (g f)) := by
  classical
  let φ : MvPolynomial σ k →+* MvPolynomial (↥(Sᶜ)) L :=
    eval₂Hom (C.comp (g.comp C)) fun j =>
      if h : j ∈ S then C (g (X j)) else X ⟨j,h⟩
  have hfree (j : ↥(Sᶜ)) : φ (X j.val) = X j := by
    have hj : j.val ∉ S := j.property
    simp [φ,hj]
  have hkeep (f : MvPolynomial σ k) (hf : f ∈ supported k S) : φ f = C (g f) := by
    change φ f = (C.comp g) f
    apply hom_congr_vars _ _ rfl
    · apply RingHom.ext
      intro b
      simp [φ]
    · intro j hj _
      simp [φ,mem_supported.mp hf hj]
  let ρ : MvPolynomial (↥(Sᶜ)) L →+* L := eval (fun j => g (X j.val))
  have hρ : ρ.comp φ = g := by
    apply ringHom_ext'
    · apply RingHom.ext
      intro b
      simp [ρ,φ]
    · intro j
      by_cases hj : j ∈ S <;> simp [ρ,φ,hj]
  refine ⟨φ, ⟨?_,?_,?_,?_⟩,hfree,hkeep⟩
  · intro f
    constructor
    · intro h
      rw [← hg,← hρ,RingHom.comp_apply,h,map_zero]
    · rintro ⟨b,rfl⟩
      rw [map_mul,hkeep H hs,(hg H).mpr (dvd_refl _),map_zero,zero_mul]
  · intro b
    simp [φ]
  · intro j hj
    simp [φ,hj]
  · intro j hj
    simp [φ,hj]

/-- The fraction field of the full hypersurface ring supplies a generic
    point. Its larger coefficient field does not identify any of the
    independent variables in the target polynomial ring. -/
theorem makeChart [Infinite k] (H : MvPolynomial σ k) (S : Set σ)
    (hprime : Prime H) (hs : H ∈ supported k S) :
    ∃ (L : Type (max u v)) (_ : Field L) (_ : Infinite L)
      (φ : MvPolynomial σ k →+* MvPolynomial (↥(Sᶜ)) L),
      Chart H S φ ∧ ∀ j : ↥(Sᶜ), φ (X j.val) = X j := by
  let I := Ideal.span {H}
  have hI : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hprime
  let R := MvPolynomial σ k ⧸ I
  let L := FractionRing R
  let η := algebraMap R L
  let g := η.comp (Ideal.Quotient.mk I)
  have hg (f : MvPolynomial σ k) : g f = 0 ↔ H ∣ f := by
    rw [show g f = _ from RingHom.comp_apply _ _ f,
      map_eq_zero_iff η (IsFractionRing.injective R L)]
    exact Ideal.Quotient.eq_zero_iff_dvd _ _
  obtain ⟨φ,hφ,hfree,_⟩ := chart_of_generic H S hs g hg
  exact ⟨L,inferInstance,Infinite.of_injective (g.comp C) (g.comp C).injective,φ,hφ,hfree⟩

#print axioms makeChart
end
end Buchi.S9.Reduction.System
