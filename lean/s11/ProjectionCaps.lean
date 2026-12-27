import MomentCaps
import ComponentBound

namespace Buchi.S11
noncomputable section
open BuchiS8

def lastK : ℕ := R^80 * invC
def jStar : ℕ := R^14 * invC
def projD : ℕ := R^64
def M₁ : ℕ := 8 * (S10.degreeCap + 2)^2
def d₀ : ℕ := halfK + (R+1)*N₀ + 2*projD

private theorem add_scaled (a b u : ℕ) (hu : 0 < u) : a*u+b ≤ (a+b)*u := by
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right b hu) _

private theorem spend_half {a b c k : ℕ} (h : (a+b+c)*2 < k) :
    k/2+a+b+c < k := by omega

/-- Compare the coefficients of the common factor 1/c. The unscaled
    summands are bounded by multiplying them by this positive integer. -/
private theorem scaled_caps (r m u n j d k b a t : ℕ) (hu : 0 < u)
    (hn : n = r^4*u) (hj' : j = r^14*u) (hd : d = r^64)
    (hk' : k = r^80*u) (hb : b = r^100*u) (ha : a = b/2) (ht : t = a+(r+1)*n+2*d)
    (hc : 4*m*((r+1)*r^4+r) < r^9)
    (hg : (r^9+1)*r^4 < r^14)
    (hj : r^14*(r^64+r) < r^80)
    (hk : ((r+1)*r^4+2*r^64+4*r^80)*2 < r^100)
    (hl : (r+1)*r^4+r < r^80) :
    4*m*((r+1)*n+r) < r^9*u ∧
    (r^9*u+1)*r^4 < j ∧
    j*(d+r) < k ∧
    t+4*k < b ∧
    (r+1)*n+r < k := by
  rw [ht, hn, hj', hd, hk', ha, hb]
  have hL : (r+1)*(r^4*u)+r ≤ ((r+1)*r^4+r)*u := by
    rw [← Nat.mul_assoc]
    exact add_scaled _ _ _ hu
  refine ⟨?_, ?_, ?_, ?_, hL.trans_lt (Nat.mul_lt_mul_of_pos_right hl hu)⟩
  · refine (Nat.mul_le_mul_left _ hL).trans_lt ?_
    rw [← Nat.mul_assoc (4*m)]
    exact Nat.mul_lt_mul_of_pos_right hc hu
  · refine (Nat.mul_le_mul_right _ (add_scaled _ _ _ hu)).trans_lt ?_
    rw [Nat.mul_right_comm]
    exact Nat.mul_lt_mul_of_pos_right hg hu
  · rw [Nat.mul_right_comm]
    exact Nat.mul_lt_mul_of_pos_right hj hu
  · apply spend_half
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right hk hu)
    rw [Nat.mul_right_comm _ 2 u, Nat.add_mul _ (4*r^80) u,
      Nat.mul_assoc 4, ← Nat.mul_assoc (r+1)]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (add_scaled _ _ _ hu) _)

/-- §11.2: the projection degree, cost, weight gap, divisor power,
    final multiplier and final witness budgets, in that order. -/
theorem projection_caps :
    4*R^2*R ≤ projD ∧
    4*M₁*((R+1)*N₀+R) < R^9*invC ∧
    (R^9*invC+1)*R^4 < jStar ∧
    jStar*(projD+R) < lastK ∧
    d₀+4*lastK < primeK ∧
    (R+1)*N₀+R < lastK :=
  ⟨by decide +kernel, scaled_caps R M₁ invC N₀ jStar projD lastK primeK halfK d₀ invC_pos
    rfl rfl rfl rfl rfl rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩

#print axioms projection_caps
end
end Buchi.S11
