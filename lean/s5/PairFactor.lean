import PairFactorParts

open Finset
namespace Buchi.S5

variable (Y : Fin 5 → ℕ) (hy : ∀ i, 0 < Y i)
    (ht : ∀ i j l : Fin 5, i ≠ j → i ≠ l → j ≠ l →
      ∀ z : ℕ, z ∣ Y i → z ∣ Y j → z ∣ Y l → z ∣ 4)
include hy ht

/-- At each prime the omitted three valuations are bounded separately
    by the valuation of 4. This gives a global factor of 4³, not a
    separate constant for every prime. -/
theorem pair_factor_compare (pick : ℕ → Fin 10)
    (hr : ∀ p l, l ≠ pairL (pick p) → l ≠ pairR (pick p) →
      (Y l).factorization p ≤ (Y (pairL (pick p))).factorization p ∧
      (Y l).factorization p ≤ (Y (pairR (pick p))).factorization p) :
    (∏ ν, pairU (pairPart Y pick) ν) ∣ (∏ i, Y i) ∧
    (∏ i, Y i) ∣ 2^6 * ∏ ν, pairU (pairPart Y pick) ν := by
  have hb (p : ℕ) (hp : p.Prime) (l : Fin 5)
      (hl : l ≠ pairL (pick p)) (hr' : l ≠ pairR (pick p)) :
      (Y l).factorization p ≤ (4 : ℕ).factorization p := by
    obtain ⟨ha,hb⟩ := hr p l hl hr'
    apply (hp.pow_dvd_iff_le_factorization (by decide : (4 : ℕ) ≠ 0)).mp
    exact ht _ _ l (pair_ne _) hl.symm hr'.symm _
      ((hp.pow_dvd_iff_le_factorization (hy _).ne').mpr ha)
      ((hp.pow_dvd_iff_le_factorization (hy _).ne').mpr hb)
      ((hp.pow_dvd_iff_le_factorization (hy _).ne').mpr le_rfl)
  have hY : (∏ i, Y i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (hy i).ne'
  have hU : (∏ ν, pairU (pairPart Y pick) ν) ≠ 0 :=
    prod_ne_zero_iff.mpr fun ν _ => (part_u_pos Y pick hy ν).ne'
  have hv (p : ℕ) (hp : p.Prime) := split_five (pick p)
    (fun i => (Y i).factorization p) _ (hb p hp)
  constructor
  · apply (Nat.factorization_prime_le_iff_dvd hU hY).mp
    intro p hp
    rw [parts_value Y pick hy,Nat.factorization_prod_apply (fun i _ => (hy i).ne')]
    exact (hv p hp).1
  · rw [show (2 : ℕ)^6 = 4^3 by decide]
    have hn : (4 : ℕ)^3 ≠ 0 := by decide
    apply (Nat.factorization_prime_le_iff_dvd hY (mul_ne_zero hn hU)).mp
    intro p hp
    rw [Nat.factorization_prod_apply (fun i _ => (hy i).ne'),
      Nat.factorization_mul hn hU,Finsupp.add_apply,parts_value Y pick hy,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact (hv p hp).2

/-- Assign each prime to its two largest root valuations. Distinct
    pairs are coprime; no such condition is imposed inside one pair. -/
theorem pair_factor : ∃ d : Fin 10 → Fin 5 → ℕ, PairFactors Y d := by
  choose pick hr using fun p : ℕ => top_pair (fun i => (Y i).factorization p)
  obtain ⟨h₁,h₂⟩ := pair_factor_compare Y hy ht pick hr
  refine ⟨pairPart Y pick,part_pos Y pick hy,part_outside Y pick,part_dvd Y pick,
    parts_prod_dvd Y pick hy,part_u_coprime Y pick hy,?_,?_⟩
  · exact Nat.le_of_dvd (prod_pos fun i _ => hy i) h₁
  · exact Nat.le_of_dvd
      (Nat.mul_pos (by decide) (prod_pos fun ν _ => part_u_pos Y pick hy ν)) h₂

#print axioms pair_factor
end Buchi.S5
