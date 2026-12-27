import FactorLocalization
import Mathlib

open Polynomial
namespace Buchi.S11

/-- A common divisor vanishing at the point would have a prime factor
vanishing there as well. The chosen nonzero member rules out the zero divisor. -/
theorem no_common_zero {k E : Type} [Field k] [Field E] (atPoint : k[X][X] →+* E)
    (s : Set k[X][X]) (B : k[X][X]) (hb : B ≠ 0) (hm : B ∈ s)
    (hex : ∀ C, Prime C → atPoint C = 0 → (∀ V ∈ s, C ∣ V) → False)
    (G : k[X][X]) (hd : ∀ V ∈ s, G ∣ V) : atPoint G ≠ 0 := by
  revert hd
  refine UniqueFactorizationMonoid.induction_on_prime G ?_ ?_ ?_
  · intro hd
    exact (hb (zero_dvd_iff.mp (hd B hm))).elim
  · intro u hu _
    exact (hu.map atPoint).ne_zero
  · intro a p _ hp ih hd
    rw [map_mul]
    exact mul_ne_zero
      (fun h => hex p hp h (fun V hV => (dvd_mul_right p a).trans (hd V hV)))
      (ih (fun V hV => (dvd_mul_left a p).trans (hd V hV)))

variable {k : Type} [Field k] {B C : k[X][X]} {R : ℕ}

theorem prime_top_pos (hc : Prime C) : 0 < C.leadingCoeff.natDegree + C.natDegree := by
  by_contra! hn
  have hx : C.leadingCoeff.natDegree = 0 := by omega
  have hy : C.natDegree = 0 := by omega
  have he : C = Polynomial.C C.leadingCoeff := by
    simpa only [leadingCoeff, hy] using eq_C_of_natDegree_eq_zero hy
  have hu : IsUnit C.leadingCoeff := by
    rw [eq_C_of_natDegree_eq_zero hx, isUnit_C]
    have hne := leadingCoeff_ne_zero.mpr hc.ne_zero
    rw [eq_C_of_natDegree_eq_zero hx, C_ne_zero] at hne
    exact isUnit_iff_ne_zero.mpr hne
  exact hc.not_isUnit (he.symm ▸ isUnit_C.mpr hu)

/-- The top Y coefficient of C^m retains the X contribution even if
the curve is vertical. No choice of a preferred projection is needed. -/
theorem factor_localization_all (hb : B ≠ 0) (hc : Prime C) (hd : C ∣ B)
    (db : ∀ i ∈ B.support, (B.coeff i).natDegree + i < R) :
    ∃ m : ℕ, 0 < m ∧ m < R ∧ ∃ Q : k[X][X], B = C ^ m * Q ∧ ¬ C ∣ Q ∧
      (∀ i ∈ Q.support, (Q.coeff i).natDegree + i < R) := by
  obtain ⟨m, hm, Q, he, hq⟩ := factor_remove hb hc hd
  refine ⟨m, hm, ?_, Q, he, hq, factor_degree_lt hb ⟨C ^ m, he.trans (mul_comm _ _)⟩ db⟩
  have ht : (C^m).leadingCoeff.natDegree + (C^m).natDegree < R :=
    factor_degree_lt hb (show C^m ∣ B from ⟨Q, he⟩) db _
      (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr (pow_ne_zero m hc.ne_zero)))
  rw [leadingCoeff_pow, natDegree_pow, natDegree_pow, ← Nat.mul_add] at ht
  exact (Nat.le_mul_of_pos_right _ (prime_top_pos hc)).trans_lt ht

end Buchi.S11
