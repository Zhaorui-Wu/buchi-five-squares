import VerticalField

open Polynomial
namespace Buchi.S9

variable {R : Type*} [CommRing R]

/-- Truncated polynomial representatives are enough for shifting an
    ideal membership identity. The shift need not be a homomorphism
    into the full polynomial ring (e.g. on a field of fractions). -/
theorem shift_span_truncated (P : ℕ) (T : R → R[X])
    (ha : ∀ f g, X^P ∣ T (f+g) - (T f + T g))
    (hm : ∀ f g, X^P ∣ T (f*g) - T f * T g)
    (s : Set R) (I : Ideal R)
    (hs : ∀ f ∈ s, ∀ j < P, (T f).coeff j ∈ I)
    {F : R} (hF : F ∈ Ideal.span s) : ∀ j < P, (T F).coeff j ∈ I := by
  have hadd : ∀ f g j, j < P → (T (f+g)).coeff j = (T f).coeff j + (T g).coeff j := by
    intro f g j hj
    have h := X_pow_dvd_iff.mp (ha f g) j hj
    rwa [coeff_sub, coeff_add, sub_eq_zero] at h
  induction hF using Submodule.span_induction with
  | mem f hf => exact hs f hf
  | zero =>
    intro j hj
    have h := hadd 0 0 j hj
    rw [zero_add] at h
    have hz : (T 0).coeff j = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    rw [hz]
    exact zero_mem _
  | add f g _ _ hf hg =>
    intro j hj
    rw [hadd f g j hj]
    exact add_mem (hf j hj) (hg j hj)
  | smul a f _ hf =>
    intro j hj
    have h := X_pow_dvd_iff.mp (hm a f) j hj
    rw [coeff_sub, sub_eq_zero] at h
    rw [smul_eq_mul, h, coeff_mul]
    apply Ideal.sum_mem
    intro ij hij
    have hle := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    exact Ideal.mul_mem_left _ _ (hf ij.2 (by omega))

/-- Restricting a truncated translation to an invariant subring preserves
    multiplicativity modulo t^P. No untruncated compatibility is used. -/
theorem restrict_shift_mul {S : Type*} [CommRing S] (P : ℕ) (T : R → R[X])
    (hm : ∀ f g, X^P ∣ T (f*g) - T f * T g)
    (ι : S →+* R) (hinj : Function.Injective ι) (τ : S → S[X])
    (hc : ∀ f, X^P ∣ T (ι f) - (τ f).map ι) (f g : S) :
    X^P ∣ τ (f*g) - τ f * τ g := by
  have hd := dvd_add (dvd_mul_of_dvd_right (hc g) (T (ι f)))
    (dvd_mul_of_dvd_left (hc f) ((τ g).map ι))
  rw [mul_sub, sub_mul, sub_add_sub_cancel] at hd
  have he := dvd_add (hm (ι f) (ι g)) hd
  rw [sub_add_sub_cancel, ← map_mul] at he
  have ht := dvd_sub he (hc (f*g))
  rw [sub_sub_sub_cancel_left, ← Polynomial.map_mul, ← Polynomial.map_sub] at ht
  apply X_pow_dvd_iff.mpr
  intro j hj
  have h := X_pow_dvd_iff.mp ht j hj
  rw [coeff_map] at h
  exact hinj (h.trans (map_zero ι).symm)

/-- §9.3 over the full positive-slot algebra, after coefficient descent.
    Only the jets of the generators s need to be in I. The univariate
    representatives τ must agree with the ambient shift through P−1;
    their constant term and product law are then automatic. -/
theorem vertical_unit_from_generators {K σ : Type*} [Field K]
    (K₀ : Type*) [Field K₀] [Algebra K₀ K]
    (p P : ℕ) [Fact p.Prime] [CharP K₀ p] [PerfectRing K₀ p] [CharP K p]
    (x : K) [Algebra.IsSeparable (IntermediateField.adjoin K₀ ({x} : Set K)) K]
    (d : Derivation (frobenius K p).fieldRange K K) (hx : d x = 1)
    (v : σ) (T : MvPolynomial σ K → (MvPolynomial σ K)[X])
    (h0 : ∀ f, (T f).coeff 0 = f)
    (ha : ∀ f g, X^P ∣ T (f+g) - (T f + T g))
    (hm : ∀ f g, X^P ∣ T (f*g) - T f * T g)
    (τ : K[X] → K[X][X])
    (hc : ∀ f, X^P ∣ T (toMvPolynomial v f) - (τ f).map (toMvPolynomial v).toRingHom)
    (h1 : ∀ f n, ((τ f).coeff 1).coeff n =
        d (f.coeff n) - x^(p-1) * f.derivative.coeff n)
    (s : Set (MvPolynomial σ K)) (I : Ideal (MvPolynomial σ K))
    (hs : ∀ f ∈ s, ∀ j < P, (T f).coeff j ∈ I)
    (g : K[X]) (hg : g.Monic) (hd : g.natDegree < P)
    (hi : Polynomial.aeval (MvPolynomial.X v : MvPolynomial σ K) g ∈ Ideal.span s) :
    I = ⊤ := by
  let ι : K[X] →+* MvPolynomial σ K := (toMvPolynomial v).toRingHom
  have hinj : Function.Injective ι := toMvPolynomial_injective v
  have hcoeff : ∀ f j, j < P → (T (ι f)).coeff j = ι ((τ f).coeff j) := by
    intro f j hj
    have h := X_pow_dvd_iff.mp (hc f) j hj
    rw [coeff_sub, sub_eq_zero, coeff_map] at h
    exact h
  have ht : ∀ f, (τ f).coeff 0 = f := by
    intro f
    exact hinj ((hcoeff f 0 (by omega)).symm.trans (h0 _))
  refine vertical_unit_separable K₀ p P x d hx τ ht
    (restrict_shift_mul P T hm ι hinj τ hc) h1 g hg.ne_zero hd ι I ?_
  intro j hj
  rw [← hcoeff g j hj]
  exact shift_span_truncated P T ha hm s I hs hi j hj

#print axioms vertical_unit_from_generators
end Buchi.S9
