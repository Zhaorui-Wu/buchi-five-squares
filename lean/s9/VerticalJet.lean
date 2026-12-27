import Thicken

open Polynomial
namespace Buchi.S9

variable {R : Type*} [CommRing R]

/-- Only truncated multiplicativity is needed: the representatives τ f
    do not need to give a homomorphism to the untruncated polynomial ring. -/
theorem vertical_product (P : ℕ) (τ : R → R[X])
    (hm : ∀ f g, X^P ∣ τ (f*g) - τ f * τ g) (F Q : R) (n : ℕ) :
    X^P ∣ τ (F^n * Q) - τ F ^ n * τ Q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    have h := dvd_add (hm F (F^n * Q)) (dvd_mul_of_dvd_right ih (τ F))
    rwa [mul_sub, sub_add_sub_cancel] at h

/-- At a prime factor F of multiplicity n, the n-th jet is nonzero
    modulo F if (τ F)[1] and the complementary factor are nonzero there. -/
theorem vertical_jet_ndvd (P : ℕ) (τ : R → R[X]) (h0 : ∀ f, (τ f).coeff 0 = f)
    (hm : ∀ f g, X^P ∣ τ (f*g) - τ f * τ g)
    (F Q : R) (hf : Prime F) (h1 : ¬ F ∣ (τ F).coeff 1) (hq : ¬ F ∣ Q)
    (n : ℕ) (hn : n < P) : ¬ F ∣ (τ (F^n * Q)).coeff n := by
  obtain ⟨B,hB⟩ := vertical_product P τ hm F Q n
  have hb := congrArg (fun f : R[X] => f.coeff n) hB
  rw [coeff_sub, coeff_X_pow_mul', ite_eq_right (not_le.mpr hn), sub_eq_zero] at hb
  rw [hb]
  have ht : X ∣ τ F - C F := by
    rw [X_dvd_iff, coeff_sub, h0, coeff_C_zero, sub_self]
  obtain ⟨A,hA⟩ := ht
  have he := sub_eq_iff_eq_add'.mp hA
  rw [he, coeff_add, coeff_C, ite_eq_right (by decide), zero_add, coeff_X_mul] at h1
  rw [he]
  intro hd
  have hh := dvd_sub hd (top_mod F A (τ Q) n)
  rw [sub_sub_cancel, h0] at hh
  exact (hf.dvd_or_dvd hh).elim (fun e => h1 (hf.dvd_of_dvd_pow e)) hq

open Submodule.IsPrincipal

/-- The univariate factor step of §9.3, with the image ideal in an
    arbitrary ambient ring (e.g. L[Z₁,…,Z₂₁]). No separability assumption
    on the factors of g; the transversality condition is on the translation. -/
theorem vertical_unit_of_transverse {K : Type*} [Field K]
    (P : ℕ) (τ : K[X] → K[X][X]) (h0 : ∀ f, (τ f).coeff 0 = f)
    (hm : ∀ f g, X^P ∣ τ (f*g) - τ f * τ g)
    (h1 : ∀ F : K[X], F.Monic → Irreducible F → ¬ F ∣ (τ F).coeff 1)
    (g : K[X]) (hg : g ≠ 0) (hd : g.natDegree < P)
    (ι : K[X] →+* R) (I : Ideal R)
    (hi : ∀ j < P, ι ((τ g).coeff j) ∈ I) : I = ⊤ := by
  classical
  let J := I.comap ι
  have hj : ∀ j < P, generator J ∣ (τ g).coeff j :=
    fun j hj => (mem_iff_generator_dvd J).mp (hi j hj)
  have hg' := hj 0 (by omega)
  rw [h0] at hg'
  by_contra hn
  have hu : ¬ IsUnit (generator J) := fun hu =>
    hn (Ideal.comap_eq_top_iff.mp (J.eq_top_of_isUnit_mem (generator_mem J) hu))
  obtain ⟨f, hf, hf'⟩ :=
    WfDvdMonoid.exists_irreducible_factor hu (ne_zero_of_dvd_ne_zero hg hg')
  let F := normalize f
  have hf1 : F.Monic := monic_normalize hf.ne_zero
  have hf2 : Irreducible F := (normalize_associated f).irreducible_iff.mpr hf
  have hf3 : F ∣ generator J := normalize_dvd_iff.mpr hf'
  obtain ⟨n,Q,hq,he⟩ := WfDvdMonoid.max_power_factor hg hf2
  have hle := natDegree_le_of_dvd (show F^n ∣ g from ⟨Q, he⟩) hg
  rw [natDegree_pow] at hle
  have hn' : n < P :=
    lt_of_le_of_lt ((Nat.le_mul_of_pos_right n hf2.natDegree_pos).trans hle) hd
  have hx := hf3.trans (hj n hn')
  rw [he] at hx
  exact vertical_jet_ndvd P τ h0 hm F Q hf2.prime (h1 F hf1 hf2) hq n hn' hx

#print axioms vertical_unit_of_transverse
end Buchi.S9
