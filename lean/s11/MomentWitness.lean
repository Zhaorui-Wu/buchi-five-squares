import Mathlib

open Polynomial
namespace Buchi.S11

variable {S : Type} [CommRing S] (σ : S →+* S[X])

private theorem mult_bound {x y : S} {a b : ℕ}
    (hx : (σ x).natDegree ≤ a) (hy : (σ y).natDegree ≤ b) :
    (σ (x*y)).natDegree ≤ a + b := by
  rw [map_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add hx hy)

private theorem plus_bound {x y : S} {a : ℕ}
    (hx : (σ x).natDegree ≤ a) (hy : (σ y).natDegree ≤ a) :
    (σ (x+y)).natDegree ≤ a := by
  rw [map_add]
  exact (natDegree_add_le _ _).trans (max_le hx hy)

private theorem mult_discrepancy {x y : S} {e n : ℕ}
    (hx : (σ x).natDegree ≤ e) (hy : (σ y).natDegree ≤ (n-1)*e)
    (h0 : n = 0 → y = 0) : (σ (x*y)).natDegree ≤ n*e := by
  cases n with
  | zero => simp [h0 rfl]
  | succ n =>
    rw [Nat.succ_mul, Nat.add_comm]
    exact mult_bound σ hx hy

/-- In each of the two non-discrepancy branches, decrease just the exponent
still needed from that branch. The first discrepancy terminates a branch. -/
private theorem witness_aux (L B C T A D : S) (e : ℕ) (hL : L = B*C + T*A + D)
    (dL : (σ L).natDegree ≤ e) (dB : (σ B).natDegree ≤ e)
    (dBC : (σ (B*C)).natDegree ≤ e) (dA : (σ A).natDegree ≤ e)
    (dTA : (σ (T*A)).natDegree ≤ e) (N m g : ℕ) (hmg : m + g ≤ N + 1) :
    ∃ b c d : S, L^N = b*C^m + c*T^g + d*D ∧
      (σ b).natDegree ≤ N*e ∧ (σ c).natDegree ≤ N*e ∧
      (σ d).natDegree ≤ (N-1)*e ∧ (N = 0 → d = 0) := by
  have dp (n : ℕ) : (σ (L^n)).natDegree ≤ n*e := by
    rw [map_pow]
    exact natDegree_pow_le_of_le n dL
  induction N generalizing m g with
  | zero =>
    rcases (show m = 0 ∨ g = 0 by omega) with hm | hg
    · exact ⟨1, 0, 0, by simp [hm]⟩
    · exact ⟨0, 1, 0, by simp [hg]⟩
  | succ n ih =>
    cases m with
    | zero => exact ⟨L^(n+1), 0, 0, by simp, dp _, by simp⟩
    | succ m =>
      cases g with
      | zero => exact ⟨0, L^(n+1), 0, by simp, by simp, dp _, by simp⟩
      | succ g =>
        obtain ⟨b₁, c₁, d₁, h₁, db₁, dc₁, dd₁, z₁⟩ := ih m (g+1) (by omega)
        obtain ⟨b₂, c₂, d₂, h₂, db₂, dc₂, dd₂, z₂⟩ := ih (m+1) g (by omega)
        refine ⟨B*b₁ + T*A*b₂, B*C*c₁ + A*c₂, B*C*d₁ + T*A*d₂ + L^n, ?_, ?_, ?_, ?_,
          by simp⟩
        · calc
            L^(n+1) = B*C*L^n + T*A*L^n + L^n*D := by
              rw [pow_succ, hL]
              ring
            _ = _ := by
              rw [congrArg (B*C * ·) h₁, congrArg (T*A * ·) h₂, pow_succ, pow_succ]
              ring
        · rw [Nat.succ_mul, Nat.add_comm]
          exact plus_bound σ (mult_bound σ dB db₁) (mult_bound σ dTA db₂)
        · rw [Nat.succ_mul, Nat.add_comm]
          exact plus_bound σ (mult_bound σ dBC dc₁) (mult_bound σ dA dc₂)
        · exact plus_bound σ (plus_bound σ (mult_discrepancy σ dBC dd₁ z₁)
            (mult_discrepancy σ dTA dd₂ z₂)) (dp n)

/-- The §11 moment power restores the curve factor, pays the shifted
divisor, or exposes a discrepancy. No degree hypothesis on D is needed. -/
theorem moment_witness (L B C T A D : S) (N m g e : ℕ)
    (hL : L = B*C + T*A + D) (hm : m ≤ N) (hg : g ≤ N-m+1)
    (dL : (σ L).natDegree ≤ e) (dB : (σ B).natDegree ≤ e)
    (dBC : (σ (B*C)).natDegree ≤ e) (dA : (σ A).natDegree ≤ e)
    (dTA : (σ (T*A)).natDegree ≤ e) :
    ∃ b c d : S, L^N = b*C^m + c*T^g + d*D ∧
      (σ b).natDegree ≤ N*e ∧ (σ c).natDegree ≤ N*e ∧ (σ d).natDegree ≤ (N-1)*e := by
  obtain ⟨b,c,d,h,db,dc,dd,_⟩ :=
    witness_aux σ L B C T A D e hL dL dB dBC dA dTA N m g (by omega)
  exact ⟨b,c,d,h,db,dc,dd⟩

theorem moment_witness_plain (L B C T A D : S) (N m g : ℕ)
    (hL : L = B*C + T*A + D) (hm : m ≤ N) (hg : g ≤ N-m+1) :
    ∃ b c d : S, L^N = b*C^m + c*T^g + d*D := by
  have h0 (x : S) : (Polynomial.C x).natDegree ≤ 0 := by simp
  obtain ⟨b,c,d,h,_⟩ := moment_witness Polynomial.C L B C T A D N m g 0 hL hm hg
    (h0 _) (h0 _) (h0 _) (h0 _) (h0 _)
  exact ⟨b,c,d,h⟩

end Buchi.S11
