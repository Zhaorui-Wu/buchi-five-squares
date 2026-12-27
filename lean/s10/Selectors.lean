import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

namespace Buchi.Interpolation
variable {R Q : Type} [CommRing R] [DecidableEq Q]

/-- y = v₀-a. After rescaling the cofactor of the eliminant at a and
multiplying by the missing powers of y, it gives y^d(1-y*b) in I.
The positive-weight jet ideal J contains a power of y. -/
theorem cancelCofactor (I J : Ideal R) (y b : R) (d : ℕ)
    (hg : y^d * (1-y*b) ∈ I) (hn : ∃ n : ℕ, y^n ∈ J) :
    y^d ∈ I ⊔ J := by
  let K := I ⊔ J
  have h (n : ℕ) : y^d * y^n ∈ K → y^d ∈ K := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro hnext
      apply ih
      have h0 : y^d * (1-y*b) ∈ K := (le_sup_left : I ≤ K) hg
      have he : y^d * y^n = y^n * (y^d * (1-y*b)) + b * (y^d * y^(n+1)) := by ring
      rw [he]
      exact K.add_mem (K.mul_mem_left _ h0) (K.mul_mem_left _ hnext)
  obtain ⟨n,hn⟩ := hn
  exact h n (K.mul_mem_left _ ((le_sup_right : J ≤ K) hn))

def selector (d : ℕ) (L : R) := 1 - (1-L^d)^d

theorem separate (I J : Ideal R) (p q : Q) (y b L : R) (d : ℕ)
    (hg : y^d * (1-y*b) ∈ I) (hn : ∃ n : ℕ, y^n ∈ J)
    (hl : y ∣ L - (if p = q then 1 else 0)) :
    selector d L - (if p = q then 1 else 0) ∈ I ⊔ J := by
  have hd : y^d ∣ selector d L - (if p = q then 1 else 0) := by
    unfold selector
    split at hl <;> rename_i h
    · rw [ite_eq_left h, sub_right_comm, sub_self, zero_sub]
      have hl' : y ∣ 1 - L := by simpa using dvd_neg.mpr hl
      have hy := hl'.trans (sub_dvd_pow_sub_pow 1 L d)
      rw [one_pow] at hy
      exact dvd_neg.mpr (pow_dvd_pow_of_dvd hy d)
    · rw [ite_eq_right h, sub_zero]
      rw [sub_zero] at hl
      have hh := sub_dvd_pow_sub_pow (1 : R) (1-L^d) d
      rw [one_pow, sub_sub_cancel] at hh
      exact (pow_dvd_pow_of_dvd hl d).trans hh
  obtain ⟨r,hr⟩ := hd
  rw [hr, mul_comm]
  exact (I ⊔ J : Ideal R).mul_mem_left _ (cancelCofactor I J y b d hg hn)

#print axioms separate
end Buchi.Interpolation
