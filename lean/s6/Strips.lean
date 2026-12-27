/- §6: exact integer evaluation of the alternative strip formula (see Strips.md).
   No Mathlib, native_decide or supplied numerical tables. -/
namespace Buchi.S6.Strips

def U : Nat := 250000
def C := 54 * U
def L := 1083 * U / 100
def b := 27 * 801880 * U / 1000000
def e := 2 * L - b
def z := (5 * L - C) / 3
def w (k : Nat) := (10 * L - 2 * C - k * e) / (6 - k)
def top (k : Nat) := 2 * (C - L) - k * (b - L) - b
def mid := 2 * (C - b) - b

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n
def choose (n k : Nat) := fact n / (fact k * fact (n-k))
def R := fact 147
def Q := fact 21
def den := 4 * Q * R * 43 * 44 * U^2 * (43*U)^42

-- R * integral in scaled y of 44 * (43U - r(y))₊^43.
-- Inputs are the two values of r, h the length of the y interval.
def line (h r s : Nat) : Nat :=
  if r == s then R * h * 44 * (43*U - r)^43
  else
    let p := min r s
    let q := max r s
    ((43*U - p)^44 - (43*U - q)^44) * (R / ((q-p) / h))

-- x runs from a to a line with endpoint values u,v; y from d to f.
-- Scale is den/4. Here i > 0; x is a CDF argument, not t.
def strip (i j d f a u v : Nat) : Nat :=
  (Q / i) * (line (f-d) (i*a+j*d) (i*a+j*f) -
             line (f-d) (i*u+j*d) (i*v+j*f))

def base (i j : Nat) (swap : Bool) : Int :=
  let tri := strip i j 0 C 0 C 0
  let lo := if swap then strip i j 0 L 0 C (C-L)
            else strip i j 0 (C-L) L C L
  let sq := strip i j 0 L 0 L L
  let rect := if swap then strip i j 0 L 0 z z
              else strip i j 0 z 0 L L
  let d1 := if swap then (lo : Int) else (tri : Int) - lo
  4 * ((tri : Int) - 5 * d1 + 10 * sq - 3 * rect)

def sum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, g => sum n g + g n

def contact (i j : Nat) : Int :=
  10 * (strip i j b (C-L) e mid e : Int) +
  sum 5 fun k =>
    ((k : Int) - 6) * strip i j (w k) L e e (top k) +
    (2 - (k : Int)) * strip i j L b e (top k) mid

def zero : Int :=
  (den / (2 * U^2) : Nat) *
    ((C^2 : Int) - 5 * (2 * (L : Int) * C - L^2) + 20 * L^2 - 6 * L * z)

-- (i=0,j>0) contributions use swapped axes in base; contact has no i=0 term.
def term (i j : Nat) : Int :=
  if i == 0 then (if j == 0 then zero else base j 0 true)
  else base i j false + contact i j

def weight (n k : Nat) : Int :=
  if k % 2 == 0 then (choose n k : Int) else -(choose n k : Int)

def gap : Int :=
  sum 22 fun i => weight 21 i * sum 22 fun j => weight 21 j * term i j

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem factExact (d n : Nat) (hd : 0 < d) (hn : d ≤ n) :
    fact n / d * d = fact n := by
  apply Nat.div_mul_cancel
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fact]
    by_cases h : d = n+1
    · rw [h]
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

-- Cross-multiplied primitive formula for nonconstant r(y), in either orientation.
theorem secant (h r s d : Nat) (hh : 0 < h) (hne : r ≠ s)
    (hd : d ≤ 147) (hs : max r s - min r s = h * d) :
    line h r s * (max r s - min r s) =
    ((43*U - min r s)^44 - (43*U - max r s)^44) * R * h := by
  have hd' : 0 < d := by
    by_cases hz : d = 0
    · rw [hz, Nat.mul_zero] at hs
      omega
    · omega
  simp only [line, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte,
    hs, Nat.mul_div_cancel_left _ hh]
  rw [Nat.mul_comm h d, ← Nat.mul_assoc, Nat.mul_assoc _ (R/d) d,
      show R / d * d = R from factExact d 147 hd' hd]

def exactWeights (n : Nat) :=
  (List.range (n+1)).all fun k => choose n k * (fact k * fact (n-k)) == fact n

theorem data :
    100 * L = 1083 * U ∧ 1000000 * b = 27 * 801880 * U ∧
    2*L = e+b ∧ 0 < e ∧ e < L ∧ L < b ∧ b < C-L ∧
    4*L < C ∧ 5*L = C + 3*z ∧ 0 < z ∧ z < L ∧
    2*C = mid + 3*b ∧ e < mid ∧
    ((List.range 5).all fun k =>
      decide (e < w k ∧ w k < L ∧ (6-k)*w k + k*e + 2*C = 10*L ∧
        top k = e + (6-k)*(L-w k) ∧
        top k + k*(b-L) + b = 2*(C-L) ∧
        top k + k*(b-L) = mid + 2*(b-L))) = true ∧
    exactWeights 21 = true ∧ exactWeights 42 = true := by
  decide +kernel

def tail := sum 22 fun j => (choose 42 j : Int) * 8239^j * 1761^(42-j)
def tNum := 101 * 1460 * tail
def tDen : Int := 100 * 10000^42
theorem discarded : tNum * 10^9 < 2458748 * tDen := by decide +kernel

def A : Int := 2^200
def etaNum : Int := 5 * 22 * 27 -- denominator 2A
def eNum := (15000 * 2 * etaNum + 1500 * 5 * 27) * 5^21 + 2 * 200 * 55 * 27
def eDen := 2 * A * 5^21
theorem transfer :
    etaNum * 10^50 < 2*A ∧ 8239 * (43*(2*A) + etaNum) < 8240 * 43 * (2*A) ∧
    eNum * 10^40 < eDen := by decide +kernel

theorem mean : gap * 10^9 ≥ 2762969 * (den : Int) := by decide +kernel

theorem combine (g t e' d r q : Int) (hd : 0 < d) (hr : 0 < r) (hq : 0 < q)
    (hg : g * 10^9 ≥ 2762969 * d) (ht : t * 10^9 < 2458748 * r)
    (he : e' * 10^40 < q) :
    (g*r*q - t*d*q - e'*d*r) * 10^9 > 304220*d*r*q := by
  have hg' := Int.mul_le_mul_of_nonneg_right hg (Int.le_of_lt (Int.mul_pos hr hq))
  have ht' := Int.mul_lt_mul_of_pos_right ht (Int.mul_pos hd hq)
  have he' := Int.mul_lt_mul_of_pos_right he (Int.mul_pos hd hr)
  have hp := Int.mul_pos (Int.mul_pos hd hr) hq
  grind

theorem remaining :
    (gap*tDen*eDen - tNum*den*eDen - eNum*den*tDen) * 10^9 >
    304220 * (den : Int) * tDen * eDen :=
  combine gap tNum eNum den tDen eDen (by decide +kernel) (by decide +kernel)
    (by decide +kernel) mean discarded transfer.2.2

#print axioms remaining

end Buchi.S6.Strips
