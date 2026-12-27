/- Finite end of the three duplication estimates. Lean core only. -/
namespace Buchi.S2
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def sq (x : Nat) : Bool := Nat.sqrt x ^ 2 == x

def screens (a b : Nat) : Bool :=
  let t := a*a
  let u := b*b
  (sq (3*(2*t+u)) && sq (6*(2*t+4*u))) ||
  (sq (4*(3*t+u)) && sq (12*(3*t+9*u))) ||
  (sq (8*(6*t+2*u)) && sq (12*(6*t+6*u)))

theorem smallCheck :
    ((List.range 11).all fun a =>
      (List.range 26).all fun b => b == 0 || a == b || !(b*b < 105 * Nat.gcd 6 (b*b)) || !screens a b) = true := by
  decide +kernel

theorem endpoints (a b : Nat) (hb : 0 < b) (ha : a*a < 105) (hu : b*b < 105 * Nat.gcd 6 (b*b))
    (hs : screens a b = true) : a = b := by
  have h1 : a < 11 := by
    apply Nat.lt_of_not_le
    intro h
    have := Nat.mul_le_mul h h
    omega
  have hle := Nat.le_of_dvd (show 0 < 6 by decide) (Nat.gcd_dvd_left 6 (b*b))
  have h2 : b < 26 := by
    apply Nat.lt_of_not_le
    intro h
    have := Nat.mul_le_mul h h
    omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp smallCheck a
    (List.mem_range.mpr h1)) b (List.mem_range.mpr h2)
  simpa [hu, hs, Nat.ne_of_gt hb] using h

#print axioms endpoints
end Buchi.S2
