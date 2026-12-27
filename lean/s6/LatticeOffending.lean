import LatticeMarks

open Arithmetic.WittCoordinateVanishing.Buchi06

namespace Buchi.S6.Lattice
noncomputable section

local notation "A₆" => BuchiS8.A

/-- The actual allowed exponents after squaring, including even G-degree. -/
def offending (p : ℕ) : Set (XY →₀ ℕ) :=
  {a | Finsupp.weight (energy p) a ≤ 43 * A₆ * p^21 / 27 ∧ a baseG < squareOrder p ∧
    ∃ w : ℕ, lowOrder p ≤ w ∧ Finsupp.weight (xWeight p) a = 2*w ∧
      w + Finsupp.weight (yWeight p) a ≤ 2 * A₆ * p^21}

variable (p : ℕ) [hp : Fact p.Prime]

theorem offending_finite : (offending p).Finite := by
  refine (Finsupp.finite_of_nat_weight_le (baseWeight p)
    (fun i => pow_ne_zero i.1.2 hp.out.ne_zero) (4 * A₆ * p ^ 21)).subset ?_
  rintro a ⟨_, _, w, _, hx, hy⟩
  change Finsupp.weight (baseWeight p) a ≤ _
  rw [weight_split, hx, show 4 * A₆ * p ^ 21 = 2 * (2 * A₆ * p ^ 21) by ring]
  omega

/-- Index j starts at the least permissible half-degree. -/
def gExponent (a : XY →₀ ℕ) (j : ℕ) :=
  2 * (lowOrder p + j) - Finsupp.weight (xWeight p) a

def gFill (a : XY →₀ ℕ) (j r : ℕ) := fill a (gExponent p a j) r

def viable (a : XY →₀ ℕ) (j : ℕ) : Prop :=
  Finsupp.weight (xWeight p) a ≤ 2 * (lowOrder p + j)

def gRows (a : XY →₀ ℕ) := contactLength 54 10.83 (0.801880 * 27) (mesh p) (X p a)

def gCols (a : XY →₀ ℕ) (j : ℕ) : ℕ := by
  classical
  exact if viable p a j then
    contactColumns 54 (mesh p) (Y p a) (halfDegree 10.83 (mesh p) j) else 0

omit [Fact p.Prime] in
theorem ceil_low : ⌈10.83 * mesh p⌉₊ = lowOrder p := by
  apply le_antisymm
  · exact le_of_not_gt (by rw [Nat.lt_ceil, ← low_threshold]; exact lt_irrefl _)
  · apply le_of_not_gt
    rw [lowOrder, low_threshold, ← Nat.lt_ceil]
    exact lt_irrefl _

omit [Fact p.Prime] in
theorem raw_limit : (54 : ℝ) * mesh p = (2 * A₆ * p ^ 21 : ℕ) := by
  unfold mesh
  push_cast
  ring

theorem lt_gRows (a : XY →₀ ℕ) (j : ℕ) (hv : viable p a j) :
    j < gRows p a ↔ lowOrder p + j ≤ 2 * A₆ * p ^ 21 ∧
      gExponent p a j < squareOrder p := by
  rw [gRows, lt_contactLength, ceil_low, raw_limit, square_threshold, gExponent,
    Nat.cast_sub (show Finsupp.weight (xWeight p) a ≤ _ from hv)]
  refine and_congr (by norm_cast) ?_
  rw [X, div_mul_eq_mul_div, add_mul, div_mul_cancel₀ _ (mesh_pos p).ne']
  push_cast
  constructor <;> intro h <;> linarith

theorem lt_gCols (a : XY →₀ ℕ) (j r : ℕ) : r < gCols p a j ↔
    viable p a j ∧ lowOrder p + j + (Finsupp.weight (yWeight p) a + r) ≤ 2 * A₆ * p ^ 21 := by
  classical
  unfold gCols
  split_ifs with h
  · rw [lt_contactColumns, halfDegree, ceil_low, sub_mul, sub_mul, raw_limit, Y,
      div_mul_cancel₀ _ (mesh_pos p).ne', div_mul_cancel₀ _ (mesh_pos p).ne',
      le_sub_iff_add_le, le_sub_iff_add_le, add_comm (r : ℝ), add_comm (_ + _), and_iff_right h]
    norm_cast
  · simp [h]

end
end Buchi.S6.Lattice
