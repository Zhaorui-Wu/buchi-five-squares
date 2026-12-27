import InputLabels
open Buchi.S7 Buchi.S10 Buchi.S11 Buchi.S11.Source06 MvPolynomial
namespace Buchi.S5.Input
noncomputable section
local notation "D" => Buchi.S10.degreeCap
local notation "scale" => (16*(M₁:ℝ))
local notation "c₀" => (invC:ℝ)⁻¹

/-- The moments are chosen before the prime. -/
structure Witness (Y : Roots) (h : ℝ) where
  shift : ℤ
  U : ℤ
  V : ℕ → ℤ
  W : ℕ → ℤ
  bound : intLogHeight shift ≤ scale - 2
  positive : 0 < T Y - shift
  large : 8/9 ≤ intLogHeight (T Y - shift) / h
  small : intLogHeight (T Y - shift) ≤ 2*h
  u₀ : 0 ≤ U
  ut : U < T Y - shift
  eq : ∀ j ≤ 2*D, V j = U * S Y ^ j + (T Y - shift) * W j
  cost : ∀ j ≤ 2*D, intLogHeight (V j) / h ≤ intLogHeight (T Y - shift) / h - 2*c₀
  quot : ∀ j ≤ 2*D, |W j| ≤ 1 + |S Y| ^ j
  det : (Matrix.of (fun i j : Fin (D+1) => V (i.val+j.val))).det ≠ 0

variable {Y : Roots} {h : ℝ} (m : Witness Y h) (d : Fin 10 → Fin 5 → ℕ)

def values : Lab → ℤ
  | .inl a => ![T Y, S Y, T Y - m.shift, m.U] a
  | .inr (.inl i) => Y i
  | .inr (.inr (.inl (e,b))) =>
    if b then ↑(Y (endpoint e) / d e.1 (endpoint e)) else ↑(d e.1 (endpoint e))
  | .inr (.inr (.inr (j,b))) => if b then m.W j.val else m.V j.val

theorem eval_pairs (a : Fin 10) : eval (values m d) (pairs a) = (pairU d a : ℤ) := by
  rw [pairs,map_mul,eval_X,eval_X,pairU,Nat.cast_mul]
  rfl

theorem val_v (j : ℕ) (hj : j ≤ 2*D) : values m d (v j) = m.V j := by
  change m.V (min j (2*D)) = _
  rw [min_eq_left hj]

theorem eval_eq (hd : PairFactors Y d) (hs : SecondDiff Y) (i : Eqn) :
    eval (values m d) (equations m.shift i) = 0 := by
  rcases i with i | i | e | j
  · rw [equations,map_sub,map_sub,eval_X,map_intCast,eval_X]
    exact sub_self _
  · rw [equations,sqRelation,map_sub,mark_map,eval_X,eval_X,map_pow,eval_X]
    exact sub_eq_zero.mpr (hs.formula i).symm
  · rw [equations,map_sub,map_mul,eval_X,eval_X,eval_X]
    apply sub_eq_zero.mpr
    change (Y (endpoint e) : ℤ) =
      d e.1 (endpoint e) * (↑(Y (endpoint e) / d e.1 (endpoint e)) : ℤ)
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (hd.dvd _ _)]
  · rw [equations,map_sub,map_add,map_mul,map_mul,map_pow,eval_X,eval_X,eval_X,eval_X,eval_X]
    exact sub_eq_zero.mpr (m.eq j.val (Nat.le_of_lt_succ j.isLt))

#print axioms eval_eq
end
end Buchi.S5.Input
