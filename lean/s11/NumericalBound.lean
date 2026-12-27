import HeightCeiling
import MomentCaps
import ComponentBound
namespace Buchi.S11.Numeric
noncomputable section

def n : ℕ := 22
def a : ℕ := 71 + 4*Buchi.S10.degreeCap
def c' : ℕ := 126*a
def d : ℕ := c'*n
def len (t : ℕ) := Nat.log2 t + 1
def v : ℕ := 2 * Nat.sqrt (len (6*d)) + 3
def coeff : ℕ := 128*n^3*v^2*d^4
def exponent : ℕ := c'*(Nat.log2 n+2)*n^2*v^2
def tailExp : ℕ := 530*(84*n+94+2000)

def Z (k : ℕ) := 2*(1000*k^8)+2
def depthThree (k n d coeff exponent tailExp : ℕ) : ℕ :=
    let U := Z k ^ (26*d+50)
    let E := Z k ^ 24
    let W := 4*2^exponent*(coeff*E^4)^d
    let m := (U+1)*W^2
    let L := ((100*m^3)^200 * 3^(100*n^2))^tailExp
    (10^4*k^8*((L+1)*U+1))^2

def roundedBits (z n d exponent tailExp lenC : ℕ) : ℕ :=
    let z₀ := 12+8*z
    let u := (26*d+50)*z₀
    let e := 24*z₀
    let w := 2+exponent+d*(lenC+4*e)
    let m₀ := u+1+2*w
    let l₀ := (200*(7+3*m₀)+200*n^2)*tailExp
    2*(14+8*z+l₀+2+u)

def F (k : ℕ) := depthThree k n d coeff exponent tailExp
def z : ℕ := 426000255484
def budget := roundedBits z n d exponent tailExp (len coeff)

theorem rounded :
    budget + 2 = 62014793139954824403370953521489442054759807969763547248536452050 ∧
    2^215 < budget + 2 ∧ budget + 2 < 2^216 := by decide +kernel

private theorem dyadic_product {r c a b t : ℕ} (hr : r = 2^a) (hc : c = 2^b)
    (he : a*100+b = t) : r^100*c = 2^t := by
  rw [hr,hc,← pow_mul,← pow_add,he]

theorem primeK_eq : primeK = 2^z :=
  dyadic_product (a := 2048) (t := z) (r := BuchiS8.R) rfl invC_eq rfl

private theorem mul {x y a b : ℕ} (hx : x ≤ 2^a) (hy : y ≤ 2^b) :
    x*y ≤ 2^(a+b) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

private theorem power {x a : ℕ} (hx : x ≤ 2^a) (t : ℕ) :
    x^t ≤ 2^(t*a) := by
  rw [Nat.mul_comm t, pow_mul]
  exact Nat.pow_le_pow_left hx _

private theorem bump {x a : ℕ} (hx : x ≤ 2^a) : x+1 ≤ 2^(a+1) := by
  rw [pow_succ, Nat.mul_two]
  exact Nat.add_le_add hx (Nat.two_pow_pos _)

private theorem boundZ {k z : ℕ} (hk : k ≤ 2^z) : Z k ≤ 2^(12+8*z) := by
  have h := bump (mul (by decide : 1000 ≤ (2:ℕ)^10) (power hk 8))
  unfold Z
  rw [show 12+8*z = (10+8*z+1)+1 by omega, pow_succ]
  change 2*(1000*k^8)+2 ≤ 2^(10+8*z+1)*2
  omega

private theorem generic_bound (k z n d coeff exponent tailExp lenC : ℕ)
    (hk : k ≤ 2^z) (hc : coeff ≤ 2^lenC) :
    depthThree k n d coeff exponent tailExp ≤ 2^(roundedBits z n d exponent tailExp lenC) := by
  unfold depthThree roundedBits
  let U := Z k ^ (26*d+50)
  let E := Z k ^ 24
  let W := 4*2^exponent*(coeff*E^4)^d
  let m := (U+1)*W^2
  let L := ((100*m^3)^200 * 3^(100*n^2))^tailExp
  let z₀ := 12+8*z
  let u := (26*d+50)*z₀
  let e := 24*z₀
  let w := 2+exponent+d*(lenC+4*e)
  let m₀ := u+1+2*w
  let l₀ := (200*(7+3*m₀)+200*n^2)*tailExp
  change (10^4*k^8*((L+1)*U+1))^2 ≤ 2^(2*(14+8*z+l₀+2+u))
  have hZ : Z k ≤ 2^z₀ := boundZ hk
  have hU : U ≤ 2^u := power hZ _
  have hE : E ≤ 2^e := power hZ _
  have hW : W ≤ 2^w :=
    mul (mul (by decide : 4 ≤ (2:ℕ)^2) (le_refl (2^exponent))) (power (mul hc (power hE 4)) d)
  have hm : m ≤ 2^m₀ := mul (bump hU) (power hW 2)
  have hL : L ≤ 2^l₀ := by
    have h3 := power (by decide : 3 ≤ (2:ℕ)^2) (100*n^2)
    rw [show 100*n^2*2 = 200*n^2 by ring] at h3
    dsimp only [l₀]
    rw [Nat.mul_comm _ tailExp]
    exact power (mul (power (mul (by decide : 100 ≤ (2:ℕ)^7) (power hm 3)) 200) h3) _
  have hLU := bump (mul (bump hL) hU)
  rw [show l₀+1+u+1 = l₀+2+u by omega] at hLU
  rw [show 14+8*z+l₀+2+u = 14+8*z+(l₀+2+u) by omega]
  exact power (mul (mul (by decide : 10^4 ≤ (2:ℕ)^14) (power hk 8)) hLU) 2

private theorem coeff_bound : coeff ≤ 2^(len coeff) := by decide +kernel

set_option maxRecDepth 4096 in
theorem threshold_bound : depthThree primeK n d coeff exponent tailExp ≤
    2^(roundedBits z n d exponent tailExp (len coeff)) := by
  exact generic_bound primeK z n d coeff exponent tailExp (len coeff) primeK_eq.le coeff_bound

theorem large_height {H : ℝ} (hH : tower216 ≤ H) : (F primeK : ℝ) < Real.log H :=
  threshold (roundedBits z n d exponent tailExp (len coeff))
    (depthThree primeK n d coeff exponent tailExp) (by decide +kernel) threshold_bound rfl hH

#print axioms large_height
end
end Buchi.S11.Numeric
