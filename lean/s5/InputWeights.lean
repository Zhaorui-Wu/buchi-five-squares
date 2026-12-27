import InputValues
import RootWeight

open Buchi.S10 Buchi.S11 Buchi.S11.Source06
namespace Buchi.S5.Input
noncomputable section

/-- All label weights use the actual integer value at the same height. -/
def weights {Y : Roots} {h : ℝ} (m : Witness Y h) (d : Fin 10 → Fin 5 → ℕ)
    (i : Lab) : ℝ :=
  intLogHeight (values m d i) / h

private theorem height_le_nat {n H : ℕ} (hh : 1 ≤ H) (hn : n ≤ H) :
    intLogHeight (n : ℤ) ≤ Real.log H := by
  rw [intLogHeight, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Real.log_le_log (by positivity)
    (max_le (by exact_mod_cast hh) (by exact_mod_cast hn))

private theorem height_mono {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) :
    intLogHeight a ≤ intLogHeight b := by
  unfold intLogHeight
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  rw [abs_of_nonneg (by exact_mod_cast ha : (0 : ℝ) ≤ a)]
  exact le_trans (by exact_mod_cast hab : (a : ℝ) ≤ b) (le_abs_self _)

/-- The one-unit allowance for division by the shift costs at most one
unit of normalized height, even at the zeroth moment. -/
private theorem quotient_height {a b : ℤ} {j : ℕ} {h : ℝ}
    (hh : 1 ≤ h) (ha : intLogHeight a ≤ 2*h) (hb : |b| ≤ 1 + |a|^j) :
    intLogHeight b / h ≤ 1 + 2*(j:ℝ) := by
  let M := max 1 |(a : ℝ)|
  have hm : 1 ≤ M := le_max_left _ _
  have hp : 0 < M := zero_lt_one.trans_le hm
  have hc : |(b : ℝ)| ≤ 1 + |(a : ℝ)|^j := by exact_mod_cast hb
  have hpow : |(a : ℝ)|^j ≤ M^j :=
    pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) j
  have h₁ : 1 ≤ M^j := one_le_pow₀ hm
  have hu : max 1 |(b : ℝ)| ≤ 2*M^j := max_le (by linarith) (by linarith)
  have ht := Real.log_le_log (by positivity) hu
  rw [Real.log_mul (by norm_num) (pow_pos hp j).ne', Real.log_pow] at ht
  have h₂ : Real.log 2 ≤ h :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by linarith)
  have h₃ : (j : ℝ) * Real.log M ≤ (j : ℝ) * (2*h) :=
    mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)
  exact (div_le_iff₀ (zero_lt_one.trans_le hh)).mpr
    (ht.trans (by linarith only [h₂,h₃]))

private theorem cap (n j : ℕ) (hj : j ≤ 2*n) :
    (2:ℝ) + 2*j ≤ 4*((8*(n+2)^2:ℕ):ℝ) := by
  have h : (j:ℝ) ≤ 2*n := by exact_mod_cast hj
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem two_cap : (2:ℝ) ≤ 4*(M₁:ℝ) := by
  simpa only [M₁, Nat.cast_zero, mul_zero, add_zero] using cap degreeCap 0 (Nat.zero_le _)

variable {Y : Roots} {H : ℕ} (hY : RootBounds Y H) (m : Witness Y (Real.log H))
  (d : Fin 10 → Fin 5 → ℕ)

include hY

theorem weight_nonneg (i : Lab) : 0 ≤ weights m d i :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) hY.log_pos.le

theorem weight_root (i : Fin 5) : weights m d (root i) ≤ 1 :=
  (div_le_one hY.log_pos).mpr
    (height_le_nat (le_trans (by decide : 1 ≤ 100) hY.large) (hY.upper i))

theorem weight_x : weights m d x ≤ 2 :=
  (div_le_iff₀ hY.log_pos).mpr hY.T_height

theorem weight_y : weights m d y ≤ 2 :=
  (div_le_iff₀ hY.log_pos).mpr hY.S_height

theorem weight_t : weights m d t ≤ 2 :=
  (div_le_iff₀ hY.log_pos).mpr m.small

theorem weight_u : weights m d u ≤ 2 :=
  (div_le_iff₀ hY.log_pos).mpr ((height_mono m.u₀ m.ut.le).trans m.small)

theorem weight_part (hd : PairFactors Y d) (e : Edge) (b : Bool) :
    weights m d (part e b) ≤ 1 := by
  have hh : 1 ≤ H := le_trans (by decide : 1 ≤ 100) hY.large
  have hu := hY.upper (endpoint e)
  cases b
  · exact (div_le_one hY.log_pos).mpr (height_le_nat hh
      ((Nat.le_of_dvd (hY.pos _) (hd.dvd e.1 _)).trans hu))
  · exact (div_le_one hY.log_pos).mpr (height_le_nat hh
      ((Nat.div_le_self _ (d e.1 (endpoint e))).trans hu))

theorem weight_moment (j : Slot) : weights m d (coord j false) ≤ 2 :=
  (m.cost j.val (Nat.le_of_lt_succ j.isLt)).trans
    ((sub_le_self _ (by positivity)).trans (weight_t hY m d))

theorem weight_v (j : ℕ) : weights m d (v j) ≤ 2 :=
  weight_moment hY m d (index j)

theorem weight_quotient (j : Slot) : weights m d (coord j true) ≤ 4*(M₁:ℝ) := by
  have hj := Nat.le_of_lt_succ j.isLt
  refine (quotient_height hY.one_le_log hY.S_height (m.quot j.val hj)).trans ?_
  exact (add_le_add_left (by norm_num : (1:ℝ) ≤ 2) _).trans (cap degreeCap j.val hj)

/-- The four scalar labels, five roots, factors and quotients, and both
families of moment labels all meet the common budget. -/
theorem weight_upper (hd : PairFactors Y d) (i : Lab) :
    weights m d i ≤ 4*(M₁:ℝ) := by
  rcases i with a | j | ⟨e,b⟩ | ⟨j,b⟩
  · refine le_trans ?_ two_cap
    fin_cases a
    · exact weight_x hY m d
    · exact weight_y hY m d
    · exact weight_t hY m d
    · exact weight_u hY m d
  · exact (weight_root hY m d j).trans ((by norm_num : (1:ℝ) ≤ 2).trans two_cap)
  · exact (weight_part hY m d hd e b).trans ((by norm_num : (1:ℝ) ≤ 2).trans two_cap)
  · cases b
    · exact (weight_moment hY m d j).trans two_cap
    · exact weight_quotient hY m d j

#print axioms weight_nonneg
#print axioms weight_upper

end
end Buchi.S5.Input
