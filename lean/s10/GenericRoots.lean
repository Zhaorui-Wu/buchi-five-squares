import FirstPlane
import Mathlib

open Polynomial Buchi.S9

namespace Buchi.S10

variable {R L : Type} [CommRing R] [IsDomain R] [Field L]

/-- Pseudo-division in the kernel: multiply by a nonzero coefficient at
each step, so no inversion in the coefficient ring is required. -/
private theorem clear_kernel (φ : R[X] →+* L) (g : R[X]) (hg : g ≠ 0) (hφ : φ g = 0)
    (hmin : ∀ q : R[X], q ≠ 0 → φ q = 0 → g.natDegree ≤ q.natDegree)
    (q : R[X]) (hq : φ q = 0) :
    ∃ a : R, a ≠ 0 ∧ g ∣ C a * q := by
  induction hd : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    by_cases hz : q = 0
    · exact ⟨1, one_ne_zero, by simp [hz]⟩
    have hle := hmin q hz hq
    have hc := leadingCoeff_ne_zero.mpr hg
    have hc' := leadingCoeff_ne_zero.mpr hz
    let t := C q.leadingCoeff * g * X^(q.natDegree - g.natDegree)
    have ht : (C g.leadingCoeff * q).degree = t.degree := by
      rw [degree_C_mul hc, degree_eq_natDegree hz]
      unfold t
      rw [degree_mul_X_pow, degree_C_mul hc', degree_eq_natDegree hg, ← Nat.cast_add,
        Nat.add_sub_of_le hle]
    have hl : (C g.leadingCoeff * q).leadingCoeff = t.leadingCoeff := by
      unfold t
      rw [leadingCoeff_mul_X_pow, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C,
        leadingCoeff_C, mul_comm]
    let r := C g.leadingCoeff * q - t
    have hr : φ r = 0 := by simp [r, t, hφ, hq]
    have hdv : g ∣ t := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    by_cases h0 : r = 0
    · exact ⟨g.leadingCoeff, hc, (sub_eq_zero.mp h0).symm ▸ hdv⟩
    have hlt : r.natDegree < n := by
      have h := degree_sub_lt_left ht (mul_ne_zero (C_ne_zero.mpr hc) hz) hl
      change r.degree < (C g.leadingCoeff * q).degree at h
      rwa [degree_C_mul hc, degree_eq_natDegree hz, degree_eq_natDegree h0, hd, Nat.cast_lt] at h
    obtain ⟨a, ha, hd'⟩ := ih _ hlt r hr rfl
    refine ⟨a * g.leadingCoeff, mul_ne_zero ha hc, ?_⟩
    have h := dvd_add hd' (dvd_mul_of_dvd_right hdv (C a))
    rw [← mul_add, show r + t = C g.leadingCoeff * q from sub_add_cancel _ _, ← mul_assoc,
      ← map_mul] at h
    exact h

private theorem prime_kernel (φ : R[X] →+* L) (hC : ∀ a : R, a ≠ 0 → φ (C a) ≠ 0)
    (f : R[X]) (hf : Prime f) (hφ : φ f = 0) (b : R[X]) : φ b = 0 ↔ f ∣ b := by
  classical
  have vanish (q : R[X]) (hd : f ∣ q) : φ q = 0 := by
    obtain ⟨a, rfl⟩ := hd
    rw [map_mul, hφ, zero_mul]
  refine ⟨fun hb => ?_, vanish b⟩
  have hex : ∃ n : ℕ, ∃ g : R[X], g ≠ 0 ∧ φ g = 0 ∧ g.natDegree = n :=
    ⟨_, f, hf.ne_zero, hφ, rfl⟩
  obtain ⟨g, hg, hgφ, hn⟩ := Nat.find_spec hex
  have hm (q : R[X]) (hq : q ≠ 0) (hφq : φ q = 0) : g.natDegree ≤ q.natDegree :=
    hn ▸ Nat.find_min' hex ⟨q, hq, hφq, rfl⟩
  obtain ⟨a, ha, t, ht⟩ := clear_kernel φ g hg hgφ hm f hφ
  have hfg : f ∣ g := by
    refine (hf.dvd_or_dvd (show f ∣ g * t from ht ▸ dvd_mul_left _ _)).resolve_right ?_
    rintro ⟨u, rfl⟩
    have he : C a = g * u := mul_right_cancel₀ hf.ne_zero
      (ht.trans (by rw [mul_comm f u, mul_assoc]))
    exact hC a ha (by rw [he, map_mul, hgφ, zero_mul])
  obtain ⟨a', ha', ht'⟩ := clear_kernel φ g hg hgφ hm b hb
  exact (hf.dvd_or_dvd (dvd_trans hfg ht')).resolve_left (fun h => hC a' ha' (vanish _ h))

/-- Adjoining a root over an injective coefficient chart introduces exactly
the equation of the prime plane curve, with the free slots left independent. -/
theorem generic_kernel {k L : Type} [Field k] [Field L] [IsAlgClosed L]
    (ρ : Slots k 21 →+* L) (hρ : Function.Injective ρ) (F : k[X][X])
    (hF : Prime F) (_hd : 0 < F.natDegree) (y : L)
    (hy : eval₂ ρ y (F.map MvPolynomial.C) = 0) :
    ∀ b : (Slots k 21)[X], eval₂RingHom ρ y b = 0 ↔ F.map MvPolynomial.C ∣ b := by
  refine prime_kernel _ ?_ _ (prime_free 21 F hF) hy
  intro a ha
  rw [coe_eval₂RingHom, eval₂_C]
  exact (map_ne_zero_iff ρ hρ).mpr ha

end Buchi.S10
