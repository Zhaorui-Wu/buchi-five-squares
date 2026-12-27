import Mathlib

/-! Remove the full common divisor (including integer content) before
homogenizing at the actual maximum degree. -/

open Polynomial
noncomputable section
namespace Buchi.S3.Param

variable {E : Type*} [Field E] {t x y : E}

/-- Deleting a common factor is legitimate even upon specialization: the
evaluated denominator is nonzero, hence so is the evaluated factor. -/
theorem reduceTriple {W U V : ℤ[X]} (hw : aeval t W ≠ 0)
    (hx : x * aeval t W = aeval t U) (hy : y * aeval t W = aeval t V) :
    ∃ d w u v : ℤ[X], W = d*w ∧ U = d*u ∧ V = d*v ∧
      (∀ c : ℤ[X], c ∣ w → c ∣ u → c ∣ v → IsUnit c) ∧
      aeval t w ≠ 0 ∧ x * aeval t w = aeval t u ∧ y * aeval t w = aeval t v := by
  let : NormalizedGCDMonoid ℤ[X] := Classical.choice inferInstance
  let d := gcd W (gcd U V)
  obtain ⟨w, hw'⟩ := show d ∣ W from gcd_dvd_left _ _
  obtain ⟨u, hu'⟩ := show d ∣ U from (gcd_dvd_right _ _).trans (gcd_dvd_left _ _)
  obtain ⟨v, hv'⟩ := show d ∣ V from (gcd_dvd_right _ _).trans (gcd_dvd_right _ _)
  rw [hw', _root_.map_mul] at hw
  obtain ⟨hd, hw₀⟩ := mul_ne_zero_iff.mp hw
  refine ⟨d, w, u, v, hw', hu', hv', ?_, hw₀, ?_, ?_⟩
  · intro c hc hc' hc''
    have h : d*c ∣ d := by
      apply dvd_gcd
      · rw [hw']; exact mul_dvd_mul_left _ hc
      apply dvd_gcd
      · rw [hu']; exact mul_dvd_mul_left _ hc'
      · rw [hv']; exact mul_dvd_mul_left _ hc''
    obtain ⟨e, he⟩ := h
    have hd' : d ≠ 0 := by rintro h; exact hd (h ▸ map_zero _)
    apply isUnit_of_dvd_one
    exact ⟨e, mul_left_cancel₀ hd' (by rw [mul_one, ← mul_assoc, ← he])⟩
  · rw [hw', hu', _root_.map_mul, _root_.map_mul, mul_left_comm] at hx
    exact mul_left_cancel₀ hd hx
  · rw [hw', hv', _root_.map_mul, _root_.map_mul, mul_left_comm] at hy
    exact mul_left_cancel₀ hd hy

/-- An explicit common degree. At least one of the homogenized coordinates
has a nonzero coefficient at infinity, even if one numerator vanishes. -/
theorem actualTripleDegree {w : ℤ[X]} (u v : ℤ[X]) (hw : w ≠ 0) :
    ∃ a : ℕ, w.natDegree ≤ a ∧ u.natDegree ≤ a ∧ v.natDegree ≤ a ∧
      (w.coeff a ≠ 0 ∨ u.coeff a ≠ 0 ∨ v.coeff a ≠ 0) := by
  let a := max w.natDegree (max u.natDegree v.natDegree)
  refine ⟨a, by omega, by omega, by omega, ?_⟩
  by_cases h : w.natDegree = a
  · exact .inl (h ▸ (mt leadingCoeff_eq_zero.mp hw : w.coeff w.natDegree ≠ 0))
  by_cases h' : u.natDegree = a
  · have hu : u ≠ 0 := by intro he; rw [he, natDegree_zero] at h'; omega
    exact .inr (.inl (h' ▸ (mt leadingCoeff_eq_zero.mp hu : u.coeff u.natDegree ≠ 0)))
  have hv : v ≠ 0 := by intro he; have he' := congrArg natDegree he; rw [natDegree_zero] at he'; omega
  have h'' : v.natDegree = a := by omega
  exact .inr (.inr (h'' ▸ (mt leadingCoeff_eq_zero.mp hv : v.coeff v.natDegree ≠ 0)))

end Buchi.S3.Param
