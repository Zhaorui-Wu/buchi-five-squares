import MomentRows
import ApplySeven

open scoped Polynomial
open Buchi.S9
namespace Buchi.S11
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] {D : ℕ}

/-- The discrepancy multipliers for the moment equations are scalars;
the only other multiplier is -U Y^r A on the discrepancy T₀ - T. -/
theorem moment_row_scaled (σ : R →+* R[X]) (s : Set R)
    (lam : Fin (D+1) → k) (V W : ℕ → R) (r : ℕ) (U Y T T₀ C A : R) (d : ℕ)
    (hσ : ∀ t : k, (σ (algebraMap k R t)).natDegree ≤ 0)
    (hV : ∀ j : Fin (D+1),
      V (r+j.val) - (U * Y^(r+j.val) + T * W (r+j.val)) ∈ scaledSpan σ s 0)
    (hC : C = (∑ j, algebraMap k R (lam j) * Y^j.val) + T₀*A)
    (hT : T₀ - T ∈ scaledSpan σ s 0) (hd : (σ (U*Y^r*A)).natDegree ≤ d) :
    momentRow lam V r - (U*Y^r*C + T*(momentRow lam W r - U*Y^r*A)) ∈
      scaledSpan σ s d := by
  have hrow : momentRow lam V r - (U*Y^r * (∑ j, algebraMap k R (lam j) * Y^j.val) +
      T * momentRow lam W r) ∈ scaledSpan σ s d := by
    rw [momentRow, momentRow, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply sum_mem
    intro j _
    have hlam : (σ (algebraMap k R (lam j))).natDegree ≤ d :=
      (hσ _).trans (Nat.zero_le d)
    have hterm := scaled_mul hlam (hV j)
    rw [Nat.add_zero, pow_add, mul_sub, mul_add, ← mul_assoc U (Y^r) (Y^j.val),
      mul_left_comm _ (U * Y^r),
      mul_left_comm _ T] at hterm
    exact hterm
  have hn : (σ (-(U*Y^r*A))).natDegree ≤ d := by simpa using hd
  rw [hC]
  have hcorr := scaled_mul hn hT
  rw [Nat.add_zero] at hcorr
  have he : momentRow lam V r -
      (U*Y^r*((∑ j, algebraMap k R (lam j) * Y^j.val) + T₀*A) +
        T*(momentRow lam W r - U*Y^r*A)) =
      (momentRow lam V r - (U*Y^r*(∑ j, algebraMap k R (lam j) * Y^j.val) +
        T*momentRow lam W r)) + -(U*Y^r*A)*(T₀-T) := by ring
  rw [he]
  exact add_mem hrow hcorr

#print axioms moment_row_scaled
end Buchi.S11
