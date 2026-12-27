import Std

namespace Buchi.S5

/-- The determinant of the columns 1, t, T+tS+t² at three marks. -/
theorem mark_det (T S i j l : Int) :
    (j-i)*(l-i)*(l-j) =
      (l-j)*(T+i*S+i^2) + (i-l)*(T+j*S+j^2) + (j-i)*(T+l*S+l^2) := by
  grind

def markVolume (i j l : Fin 5) : Nat :=
  (((j.val : Int) - i.val) * ((l.val : Int) - i.val) * ((l.val : Int) - j.val)).natAbs

theorem markVolume_values : ∀ i j l : Fin 5, i ≠ j → i ≠ l → j ≠ l →
    markVolume i j l = 2 ∨ markVolume i j l = 6 ∨
    markVolume i j l = 12 ∨ markVolume i j l = 16 := by
  decide

private theorem small_square_dvd (d n : Nat)
    (hn : n = 2 ∨ n = 6 ∨ n = 12 ∨ n = 16) (hd : d*d ∣ n) : d ∣ 4 := by
  have hd' := Nat.le_of_dvd (show 0 < n by omega) hd
  have hlt : d < 5 := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul h h
    omega
  have small : ∀ r : Fin 5,
      (r.val*r.val ∣ 2 ∨ r.val*r.val ∣ 6 ∨ r.val*r.val ∣ 12 ∨ r.val*r.val ∣ 16) →
      r.val ∣ 4 := by decide
  apply small ⟨d,hlt⟩
  rcases hn with rfl | rfl | rfl | rfl
  · exact Or.inl hd
  · exact Or.inr (Or.inl hd)
  · exact Or.inr (Or.inr (Or.inl hd))
  · exact Or.inr (Or.inr (Or.inr hd))

/-- Three roots divisible by d force d² to divide the mark determinant. -/
theorem root_dvd_det (Y : Fin 5 → Nat) (T S : Int)
    (h : ∀ i, (Y i : Int)^2 = T + (i.val : Int)*S + (i.val : Int)^2)
    (i j l : Fin 5) (d : Nat) (hi : d ∣ Y i) (hj : d ∣ Y j) (hl : d ∣ Y l) :
    d*d ∣ markVolume i j l := by
  have hs (r : Fin 5) (hr : d ∣ Y r) : ((d*d : Nat) : Int) ∣ (Y r : Int)^2 := by
    rw [Int.pow_succ _ 1, Int.pow_one]
    exact Int.mul_dvd_mul (Int.ofNat_dvd.mpr hr) (Int.ofNat_dvd.mpr hr)
  unfold markVolume
  rw [← Int.ofNat_dvd_left, mark_det T S, ← h i, ← h j, ← h l]
  exact Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_right (hs i hi))
    (Int.dvd_mul_of_dvd_right (hs j hj))) (Int.dvd_mul_of_dvd_right (hs l hl))

/-- Every common divisor of three distinct roots divides four. -/
theorem root_gcd (Y : Fin 5 → Nat) (T S : Int)
    (h : ∀ i, (Y i : Int)^2 = T + (i.val : Int)*S + (i.val : Int)^2)
    (i j l : Fin 5) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (d : Nat) (hi : d ∣ Y i) (hj : d ∣ Y j) (hl : d ∣ Y l) : d ∣ 4 :=
  small_square_dvd d _ (markVolume_values i j l hij hil hjl)
    (root_dvd_det Y T S h i j l d hi hj hl)

#print axioms root_gcd
end Buchi.S5
