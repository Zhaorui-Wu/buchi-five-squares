/- Exact leading-coefficient comparison for §10.1, using only Lean core.
   The lower-order error costs at most Y*(D+H)^n after scaling by m. -/
namespace Buchi.S10

private theorem powerBound (n D H m : Nat) (hm : 0 < m) :
    m * (m*D+H)^n ≤ (m*D^n + (D+H)^n) * m^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have coarse : (m*D+H)^n ≤ (m*(D+H))^n := by
      apply Nat.pow_le_pow_left
      rw [Nat.mul_add]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left H hm) _
    calc
      m * (m*D+H)^(n+1)
          = m * (m*D+H)^n * (m*D) + m*H * (m*D+H)^n := by
              rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_add]
              ac_rfl
      _ ≤ (m*D^n + (D+H)^n) * m^n * (m*D) + m*H * (m*(D+H))^n :=
          Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.mul_le_mul_left _ coarse)
      _ = (m*D^(n+1) + (D+H)^(n+1)) * m^(n+1) := by
          rw [Nat.mul_pow]
          simp only [Nat.pow_succ, Nat.add_mul, Nat.mul_add]
          ac_rfl

theorem leading (n s D H X Y : Nat)
    (h : ∀ m : Nat, 1 ≤ m → X * (m*s)^n ≤ Y * (m*D+H)^n) :
    X * s^n ≤ Y * D^n := by
  let m := Y * (D+H)^n + 1
  have hm : 0 < m := Nat.succ_pos _
  have estimate : (X*s^n*m) * m^n ≤ (Y*D^n*m + Y*(D+H)^n) * m^n := by
    calc
      _ = m * (X * (m*s)^n) := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ m * (Y * (m*D+H)^n) := Nat.mul_le_mul_left _ (h m hm)
      _ = Y * (m * (m*D+H)^n) := by ac_rfl
      _ ≤ Y * ((m*D^n + (D+H)^n) * m^n) :=
          Nat.mul_le_mul_left _ (powerBound n D H m hm)
      _ = _ := by rw [← Nat.mul_assoc, Nat.mul_add]; ac_rfl
  have bound := Nat.le_of_mul_le_mul_right estimate (Nat.pow_pos hm)
  apply Nat.le_of_lt_succ
  have strict : X*s^n*m < (Y*D^n).succ * m := by
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.lt_of_le_of_lt bound (Nat.lt_succ_self _)
  exact Nat.lt_of_mul_lt_mul_right strict

#print axioms leading
end Buchi.S10
