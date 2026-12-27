import VerticalJet

open Polynomial
namespace Buchi.S9

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]

/-- A derivative cannot equal x^(p−1) times a nonzero constant.
    Descending powers of x avoids a Wilson identity. -/
theorem vertical_obstruction (p : ℕ) [Fact p.Prime] [CharP K p]
    (d : Derivation k K K) (x : K) (hx : d x = 1)
    (hp : ∀ u : K, d^[p] u = 0)
    (u v : K) (hv : d v = 0) (hu : d u = x^(p-1)*v) : v = 0 := by
  have aux : ∀ n < p, ∀ z : K, d z = 0 → d^[p-n] u = x^n*z → z = 0 := by
    intro n hn
    induction n with
    | zero =>
      intro z _ he
      simpa [hp] using he.symm
    | succ n ih =>
      intro z hz he
      have hc : ((n+1 : ℕ) : K) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff K p]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hn
      apply (mul_eq_zero.mp (ih (by omega) (z * ((n+1 : ℕ) : K)) (by simp [hz]) ?_)).resolve_right hc
      rw [show p - n = p - (n + 1) + 1 by omega, Function.iterate_succ_apply', he,
        d.leibniz, hz, d.leibniz_pow, hx, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      ring
  have hpos := (Fact.out : p.Prime).pos
  exact aux (p-1) (by omega) v hv (by rwa [show p - (p-1) = 1 by omega, Function.iterate_one])

/-- A polynomial killed by ∂ₓ − x^(p−1)∂Z is a p-th power. If F_Z
    were nonzero, its leading coefficient would violate the obstruction. -/
theorem vertical_constant (p : ℕ) [Fact p.Prime] [CharP K p]
    (d : Derivation k K K) (x : K) (hx : d x = 1)
    (hp : ∀ u : K, d^[p] u = 0) (hk : ∀ u : K, d u = 0 → ∃ a : K, a^p = u)
    (F : K[X]) (he : ∀ n, d (F.coeff n) = x^(p-1) * F.derivative.coeff n) :
    ∃ G : K[X], G^p = F := by
  have hh : F.derivative = 0 := by
    by_contra h
    let n := F.derivative.natDegree
    have hz : d (F.coeff (n+1)) = 0 := by
      rw [he, coeff_eq_zero_of_natDegree_lt (show F.derivative.natDegree < n+1 from
        Nat.lt_succ_self _), mul_zero]
    have hv : d (F.derivative.coeff n) = 0 := by
      rw [coeff_derivative, ← Nat.cast_succ]
      simp [hz]
    exact (leadingCoeff_ne_zero.mpr h) (vertical_obstruction p d x hx hp _ _ hv (he n))
  have hpos := (Fact.out : p.Prime).ne_zero
  have hc : contract p F ∈ (mapRingHom (frobenius K p)).range := by
    rw [mem_map_range]
    intro n
    rw [coeff_contract hpos]
    exact hk _ (by rw [he, hh, coeff_zero, mul_zero])
  obtain ⟨G, hG⟩ := hc
  change G.map (frobenius K p) = contract p F at hG
  exact ⟨G, by rw [← map_frobenius_expand p, map_expand, hG, expand_contract p hh hpos]⟩

/-- The one-variable §9.3 unit-ideal step, with d the derivation of the
    coefficient field. The linear jet is specified coefficientwise.
    Higher jets need only be multiplicative modulo t^P. -/
theorem vertical_unit {R : Type*} [CommRing R]
    (p P : ℕ) [Fact p.Prime] [CharP K p]
    (d : Derivation k K K) (x : K) (hx : d x = 1)
    (hp : ∀ u : K, d^[p] u = 0) (hk : ∀ u : K, d u = 0 → ∃ a : K, a^p = u)
    (τ : K[X] → K[X][X]) (h0 : ∀ f, (τ f).coeff 0 = f)
    (hm : ∀ f g, X^P ∣ τ (f*g) - τ f * τ g)
    (h1 : ∀ f n, ((τ f).coeff 1).coeff n =
        d (f.coeff n) - x^(p-1) * f.derivative.coeff n)
    (g : K[X]) (hg : g ≠ 0) (hd : g.natDegree < P)
    (ι : K[X] →+* R) (I : Ideal R)
    (hi : ∀ j < P, ι ((τ g).coeff j) ∈ I) : I = ⊤ := by
  refine vertical_unit_of_transverse P τ h0 hm ?_ g hg hd ι I hi
  intro F hmon hirr hdiv
  have hz : (τ F).coeff 1 = 0 := by
    by_contra hne
    let n := ((τ F).coeff 1).natDegree
    have hle : F.natDegree ≤ n := natDegree_le_of_dvd hdiv hne
    have hv : d (F.coeff n) = 0 := by
      rcases hle.eq_or_lt with he | hl
      · rw [← he, hmon.coeff_natDegree, d.map_one_eq_zero]
      · rw [coeff_eq_zero_of_natDegree_lt hl, map_zero]
    have hder : F.derivative.coeff n = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_derivative_lt hirr.natDegree_pos.ne').trans_le hle)
    apply leadingCoeff_ne_zero.mpr hne
    change ((τ F).coeff 1).coeff n = 0
    rw [h1, hv, hder, mul_zero, sub_self]
  obtain ⟨G,hG⟩ := vertical_constant p d x hx hp hk F (fun n => by
    rw [← sub_eq_zero, ← h1, hz, coeff_zero])
  rw [← hG] at hirr
  exact not_irreducible_pow (Fact.out : p.Prime).ne_one hirr

#print axioms vertical_unit
end Buchi.S9
