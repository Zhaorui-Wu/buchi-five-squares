import Truncation
import WittScale
namespace Buchi.Witt
open WittVector

variable {S : Type} [CommRing S]

/-- Polynomial numerator of [t]^(n+1) / a through slot n. -/
def numer (a t : S) : ℕ → S
  | 0 => 1
  | n+1 => t * numer a t n + (t-a)^(n+1)

theorem numer_rel (a t : S) (n : ℕ) :
    a * numer a t n = t^(n+1) - (t-a)^(n+1) := by
  induction n with
  | zero => simp [numer]
  | succ n ih =>
    rw [numer, mul_add, mul_left_comm a t, ih]
    ring

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]

theorem err_zero (a : WittVector p R) (k n : ℕ) (h : k ≤ n) :
    truncate k ((teichmuller p (a.coeff 0)-a)^n) = 0 := by
  rw [map_pow]
  apply pow_eq_zero_of_le h
  apply base_nil
  change (WittVector.constantCoeff : WittVector p R →+* R) (teichmuller p (a.coeff 0) - a) = 0
  rw [map_sub]
  exact sub_self _

theorem denom (a : WittVector p R) (n : ℕ) :
    truncate (n+1) (a * numer a (teichmuller p (a.coeff 0)) n) =
      truncate (n+1) (teichmuller p (a.coeff 0) ^ (n+1)) := by
  rw [numer_rel, map_sub, err_zero _ _ _ le_rfl, sub_zero]

theorem compat (a : WittVector p R) (k r : ℕ) :
    truncate (k+1) (numer a (teichmuller p (a.coeff 0)) (k+r)) =
      truncate (k+1) (teichmuller p (a.coeff 0) ^ r *
        numer a (teichmuller p (a.coeff 0)) k) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, numer, map_add, err_zero _ _ _ (by omega), add_zero,
      map_mul, ih, pow_succ', mul_assoc, ← map_mul]

#print axioms denom
#print axioms compat
end Buchi.Witt
