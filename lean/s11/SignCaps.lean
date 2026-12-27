import ProjectionCaps

namespace Buchi.S11
open BuchiS8

private theorem sign_aux (r n m u j D K d : ℕ)
    (hr : 0 < r^4) (hd : d ≤ D) (hm : 4*m*((r+1)*n+r) < u)
    (hj : (u+1)*r^4 < j) (hK : j*(D+r) < K) (hn : (r+1)*n+r < K) :
    0 < j ∧ j*d ≤ K ∧ r*n+r < K ∧
      (4:ℝ)*m*((r*n+r:ℕ):ℝ) + 1 ≤ (j:ℝ) := by
  have hs : r*n+r ≤ (r+1)*n+r :=
    Nat.add_le_add_right (Nat.mul_le_mul_right n (Nat.le_succ r)) r
  have hcost : 4*m*(r*n+r) + 1 ≤ j := by
    calc
      _ ≤ u := Nat.succ_le_of_lt ((Nat.mul_le_mul_left _ hs).trans_lt hm)
      _ ≤ (u+1)*r^4 := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hr)
      _ ≤ j := hj.le
  refine ⟨(Nat.zero_le _).trans_lt hj, ?_, hs.trans_lt hn, ?_⟩
  · exact (Nat.mul_le_mul_left j (hd.trans (Nat.le_add_right _ _))).trans hK.le
  · exact_mod_cast hcost

/-- Exponent, degree, and cost inequalities used by the last sign test. -/
theorem sign_caps (d : ℕ) (hd : d ≤ projD) :
    0 < jStar ∧ jStar*d ≤ lastK ∧ R*N₀+R < lastK ∧ d₀+4*lastK < primeK ∧
      (4:ℝ)*M₁*((R*N₀+R:ℕ):ℝ) + 1 ≤ (jStar:ℝ) := by
  obtain ⟨_,hm,hj,hK,ht,hn⟩ := projection_caps
  obtain ⟨h₁,h₂,h₃,h₄⟩ :=
    sign_aux R N₀ M₁ _ jStar projD lastK d (by decide +kernel) hd hm hj hK hn
  exact ⟨h₁,h₂,h₃,ht,h₄⟩

private theorem factor_aux (r n a e D : ℕ) (he : r*e ≤ D) (hr : r*r+r ≤ D) :
    a + r*(n+e+r)+r ≤ a + (r+1)*n + 2*D := by
  rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.one_mul]
  omega

/-- Sum at most R separate projections with their witness and factor costs.
The common multiplier budget halfK is spent just once. -/
theorem factor_caps : R * (4*(R^29)^2) ≤ projD ∧
    halfK + R * (N₀ + 4*(R^29)^2 + R) + R ≤ d₀ := by
  have he : R * (4*(R^29)^2) ≤ projD := by decide +kernel
  exact ⟨he, factor_aux R N₀ halfK _ projD he (by decide +kernel)⟩

end Buchi.S11
