import JetBiMul
import JetDiff

/- Pointwise bounds for the two derivations. The same local base A is
   retained throughout the recurrence: addition costs a single exponent. -/
open NumberField Polynomial
noncomputable section
namespace Buchi.S4.Window.NF.RR.JD
variable {K : Type} [Field K] [NumberField K]
    {F G : K[X][X]} {p : Place K} {A : ℝ} {d r s : ℕ}

structure Envelope (p : Place K) (A : ℝ) (d : ℕ) : Prop where
  pos : 1 ≤ d
  conv_le : conv p d ≤ A

theorem Envelope.one (h : Envelope p A d) : 1 ≤ A := (conv_one p _).trans h.conv_le

theorem Envelope.nat (h : Envelope p A d) {n : ℕ} (hn : n ≤ d) : v p (n:K) ≤ A := by
  refine le_trans ?_ h.conv_le
  rw [conv]
  split
  · exact ((v p).apply_nat_le_self n).trans ((Nat.cast_le.mpr hn).trans
      (le_add_of_nonneg_right zero_le_one))
  · rename_i he
    exact (ultra p (Bool.eq_false_iff.mpr he)).apply_natCast_le_one (by simp) (map_one _)

theorem Envelope.diff (h : Envelope p A d) {x y : K}
    (hx : v p x ≤ A^r) (hy : v p y ≤ A^r) : v p (x-y) ≤ A^(r+1) := by
  have ha : 0 ≤ A := zero_le_one.trans h.one
  rw [sub_eq_add_neg, pow_succ]
  by_cases hp : arch p = true
  · have hc := h.conv_le
    rw [conv,if_pos hp] at hc
    have htwo : 2 ≤ A := by
      have hd : (1:ℝ) ≤ d := by exact_mod_cast h.pos
      linarith
    refine ((v p).add_le _ _).trans ?_
    rw [(v p).map_neg]
    exact (add_le_add hx hy).trans (by
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left htwo (by positivity))
  · refine (ultra p (Bool.eq_false_iff.mpr hp) _ _).trans ?_
    rw [(v p).map_neg]
    exact (max_le hx hy).trans (le_mul_of_one_le_right (by positivity) h.one)

def LocalBound (p : Place K) (A : ℝ) (F : K[X][X]) (r : ℕ) : Prop :=
  ∀ i j, v p ((F.coeff i).coeff j) ≤ A^r

theorem LocalBound.weaken (hf : LocalBound p A F r) (ha : 1 ≤ A) (hrs : r ≤ s) :
    LocalBound p A F s :=
  fun i j => (hf i j).trans (pow_le_pow_right₀ ha hrs)

theorem LocalBound.sub (hf : LocalBound p A F r) (hg : LocalBound p A G r)
    (h : Envelope p A d) : LocalBound p A (F-G) (r+1) := by
  intro i j
  rw [coeff_sub,coeff_sub]
  exact h.diff (hf i j) (hg i j)

theorem LocalBound.scalar (hf : LocalBound p A F r) {a : ℕ} (ht : v p (a:K) ≤ A^s)
    (ha : 1 ≤ A) : LocalBound p A ((a:K[X][X]) * F) (s+r) := by
  intro i j
  have cz : (a:K[X][X]) = Polynomial.C (a:K[X]) := (map_natCast _ a).symm
  have cw : (a:K[X]) = Polynomial.C (a:K) := (map_natCast _ a).symm
  rw [cz,coeff_C_mul,cw,coeff_C_mul,map_mul,pow_add]
  have : 0 ≤ A := zero_le_one.trans ha
  exact mul_le_mul ht (hf i j) ((v p).nonneg _) (by positivity)

theorem LocalBound.derivX (hf : LocalBound p A F r) (h : Envelope p A d)
    (hx : ∀ i, (F.coeff i).natDegree ≤ d) : LocalBound p A (dx F) (r+1) := by
  intro i j
  rw [coeff_dx,coeff_derivative,pow_succ]
  have : 0 ≤ A := zero_le_one.trans h.one
  by_cases hj : j+1 ≤ d
  · rw [map_mul,← Nat.cast_add_one]
    exact mul_le_mul (hf i _) (h.nat hj) ((v p).nonneg _) (by positivity)
  rw [coeff_eq_zero_of_natDegree_lt ((hx i).trans_lt (lt_of_not_ge hj)),zero_mul,map_zero]
  positivity

theorem LocalBound.derivY (hf : LocalBound p A F r) (h : Envelope p A d)
    (hy : F.natDegree ≤ d) : LocalBound p A F.derivative (r+1) := by
  intro i j
  rw [coeff_derivative,pow_succ]
  have : 0 ≤ A := zero_le_one.trans h.one
  by_cases hi : i+1 ≤ d
  · rw [← Nat.cast_add_one,← map_natCast (Polynomial.C : K →+* K[X]),
        coeff_mul_C,map_mul]
    exact mul_le_mul (hf _ j) (h.nat hi) ((v p).nonneg _) (by positivity)
  rw [coeff_eq_zero_of_natDegree_lt (hy.trans_lt (lt_of_not_ge hi)),zero_mul,
    coeff_zero,map_zero]
  positivity

theorem Envelope.factorial (h : Envelope p A d) {k : ℕ} (hk : k ≤ d) :
    v p (k.factorial:K) ≤ A^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha : 0 ≤ A := zero_le_one.trans h.one
    rw [Nat.factorial_succ,Nat.cast_mul,map_mul,pow_succ']
    exact mul_le_mul (h.nat hk) (ih ((Nat.le_succ k).trans hk)) ((v p).nonneg _) ha

theorem LocalBound.mul (hf : LocalBound p A F r) (hg : LocalBound p A G s)
    (h : Envelope p A d) (hy : F.natDegree ≤ d) (hx : ∀ i, (F.coeff i).natDegree ≤ d) :
    LocalBound p A (F*G) (2+(r+s)) := by
  intro i j
  have hc : 0 ≤ conv p d := zero_le_one.trans (conv_one p _)
  have ha := hc.trans h.conv_le
  refine (biMul p F G hy hx hf hg i j).trans ?_
  rw [pow_add,pow_add,sq]
  exact mul_le_mul_of_nonneg_right (mul_self_le_mul_self hc h.conv_le) (by positivity)

end Buchi.S4.Window.NF.RR.JD
