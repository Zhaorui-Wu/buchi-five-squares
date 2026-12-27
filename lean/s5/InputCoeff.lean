import VanishingRules
import ProjectionCaps
import MarkRows

/-! §5: coefficient and degree checks for the characteristic-zero equations
and test polynomials. Labels need not be distinct. -/

open MvPolynomial Buchi.S11 Buchi.S11.Source06 Buchi.S7
namespace Buchi.S5.InputCoeff

variable {ι : Type} {h : ℝ}
local notation "P" => MvPolynomial ι ℤ
local notation "scale" => (16 * (M₁ : ℝ))
local notation "Q₀" => Numeric.F primeK
local notation "Cond" => CharZeroCondition primeK Q₀ (scale * h)

private theorem degBound : 2 * S10.degreeCap + 2 ≤ primeK :=
  (show 2 * S10.degreeCap + 2 ≤ BuchiS8.R^100 by decide +kernel).trans
    (Nat.le_mul_of_pos_right _ invC_pos)

private theorem degTwo : 2 ≤ primeK := (Nat.le_add_left _ _).trans degBound

private theorem absX (x : ι) (m : ι →₀ ℕ) : |(X x : P).coeff m| ≤ 1 := by
  classical
  rw [coeff_X]
  split <;> simp

private theorem absPow (x : ι) (n : ℕ) (m : ι →₀ ℕ) : |((X x : P)^n).coeff m| ≤ 1 := by
  classical
  rw [coeff_X_pow]
  split <;> simp

private theorem absMulX (x : ι) {p : P} (hp : ∀ m, |p.coeff m| ≤ 1)
    (m : ι →₀ ℕ) : |(X x * p).coeff m| ≤ 1 := by
  classical
  rw [coeff_X_mul']
  split
  · exact hp _
  · simp

private theorem absC (c : ℤ) (m : ι →₀ ℕ) : |(C c : P).coeff m| ≤ |c| := by
  classical
  rw [coeff_C]
  split <;> simp [abs_nonneg]

private theorem degreeProd (x y : ι) : (X x * X y : P).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by simp)

variable (hh : (Q₀ : ℝ) ≤ h) (hh' : 0 < h)
include hh hh'

private theorem ofHeight {p : P} (hd : p.totalDegree ≤ primeK)
    (hc : ∀ m, intLogHeight (p.coeff m) ≤ scale) : Cond p := by
  refine ⟨hd, fun m => ?_⟩
  rw [mul_comm scale]
  exact mul_le_mul hh (hc m) (Real.log_nonneg (le_max_left _ _)) hh'.le

private theorem small {p : P} (hd : p.totalDegree ≤ primeK)
    (hc : ∀ m, |p.coeff m| ≤ 22) : Cond p := by
  apply ofHeight hh hh' hd
  intro m
  have hm : (2:ℝ) ≤ M₁ := by exact_mod_cast (show 2 ≤ M₁ by decide +kernel)
  have he : max 1 |(p.coeff m : ℝ)| ≤ 22 := max_le (by norm_num) (by exact_mod_cast hc m)
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only [he, hm])

theorem prod (g b : ι) : Cond (X g * X b : P) :=
  small hh hh' ((degreeProd g b).trans degTwo) fun m =>
    (absMulX g (absX b) m).trans (by norm_num)

theorem negProd (x y : ι) : Cond (-(X x * X y) : P) := by
  apply small hh hh'
  · rw [totalDegree_neg]
    exact (degreeProd x y).trans degTwo
  · intro m
    rw [coeff_neg, abs_neg]
    exact (absMulX x (absX y) m).trans (by norm_num)

theorem var (t : ι) : Cond (X t : P) :=
  small hh hh' (by rw [totalDegree_X]; exact (by decide : 1 ≤ 2).trans degTwo)
    fun m => (absX t m).trans (by norm_num)

theorem one : Cond (1 : P) := by
  apply small hh hh'
  · simp
  · classical
    intro m
    rw [coeff_one]
    split <;> norm_num

theorem prodEq (r g b : ι) : Cond (X r - X g * X b : P) := by
  apply small hh hh'
  · exact (totalDegree_sub _ _).trans ((max_le (by simp) (degreeProd g b)).trans degTwo)
  · intro m
    rw [coeff_sub]
    exact (abs_sub _ _).trans ((add_le_add (absX r m) (absMulX g (absX b) m)).trans (by decide))

theorem momentEq (v u y t w : ι) (j : ℕ) (hj : j ≤ 2 * S10.degreeCap) :
    Cond (X v - (X u * X y ^ j + X t * X w) : P) := by
  apply small hh hh'
  · refine (totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans ?_) ((degreeProd t w).trans degTwo))))
    · rw [totalDegree_X]
      exact (by decide : 1 ≤ 2).trans degTwo
    · rw [totalDegree_X, totalDegree_X_pow]
      exact le_trans (by omega : 1+j ≤ 2*S10.degreeCap+2) degBound
  · intro m
    rw [coeff_sub, AddMonoidAlgebra.coeff_add]
    refine (abs_sub _ _).trans ((add_le_add (absX v m) ((abs_add_le _ _).trans ?_)).trans
      (by decide : (1:ℤ) + (1+1) ≤ 22))
    exact add_le_add (absMulX u (absPow y j) m) (absMulX t (absX w) m)

theorem shiftEq (x t : ι) (shift : ℤ) (hshift : intLogHeight shift ≤ scale - 2) :
    Cond (X x - (shift : P) - X t) := by
  rw [show (shift : P) = C shift by simp]
  apply ofHeight hh hh'
  · exact (totalDegree_sub _ _).trans ((max_le (totalDegree_sub_C_le _ _) (by simp)).trans
      (by rw [totalDegree_X]; exact (by decide : 1 ≤ 2).trans degTwo))
  · intro m
    rw [coeff_sub, coeff_sub]
    have he : |(X x : P).coeff m - (C shift : P).coeff m - (X t : P).coeff m| ≤
        1 + |shift| + 1 :=
      (abs_sub _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add (absX x m) (absC shift m))) (absX t m))
    have her : |(((X x : P).coeff m - (C shift : P).coeff m - (X t : P).coeff m : ℤ) : ℝ)| ≤
        1 + |(shift : ℝ)| + 1 := by exact_mod_cast he
    have hm : 1 ≤ max 1 |(shift : ℝ)| := le_max_left _ _
    have hn : |(shift : ℝ)| ≤ max 1 |(shift : ℝ)| := le_max_right _ _
    unfold intLogHeight at *
    apply le_trans _ (show Real.log (3 * max 1 |(shift : ℝ)|) ≤ scale from ?_)
    · exact Real.log_le_log (by positivity)
        (max_le (by linarith only [hm]) (by linarith only [her, hm, hn]))
    · rw [Real.log_mul (by norm_num) (by positivity)]
      linarith only [hshift, Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]

theorem sq (x y : ι) (roots : Fin 5 → ι) (i : Fin 5) :
    Cond (sqRelation x y roots i) := by
  have he : sqRelation x y roots i =
      X x + C (i.val : ℤ) * X y + C ((i.val : ℤ)^2) - X (roots i)^2 := by
    simp [sqRelation, mark]
  rw [he]
  apply small hh hh'
  · apply le_trans _ degTwo
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le ((totalDegree_add _ _).trans (max_le ?_ ((totalDegree_mul _ _).trans ?_))) ?_)) ?_)
    all_goals simp only [totalDegree_X_pow, totalDegree_X, totalDegree_C]
    all_goals decide
  · intro m
    simp only [coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul]
    have hi : |(i.val : ℤ)| ≤ 4 := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (show i.val ≤ 4 from Nat.le_of_lt_succ i.isLt)
    have hy : |(i.val : ℤ) * (X y : P).coeff m| ≤ 4 := by
      rw [abs_mul]
      exact (mul_le_mul hi (absX y m) (abs_nonneg _) (by decide)).trans (by decide)
    have hc : |(C ((i.val : ℤ)^2) : P).coeff m| ≤ 16 := by
      apply (absC _ m).trans
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) hi 2).trans (by decide)
    exact (abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (absX x m) hy)) hc)) (absPow (roots i) 2 m))

#print axioms sq
#print axioms shiftEq
#print axioms momentEq
end Buchi.S5.InputCoeff
