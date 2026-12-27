import WindowMassBasic

/-! The integer evaluation step for the Runge auxiliary relation. -/
namespace Buchi.S2
open MvPolynomial
noncomputable section
local notation "R" => MvPolynomial (Fin 2) ℤ

/-- The l¹ coefficient mass bounds evaluation on an integer box. -/
theorem runge_eval_bound (P : R) {x z : ℤ} (hx : |x| ≤ z) (hz : 1 ≤ (z : ℝ)) :
    |(eval ![x,z] P : ℝ)| ≤ coeffMass P * (z : ℝ)^P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum, Int.cast_sum]
  rw [coeffMass, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_pow, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (zero_le_one.trans hz)]
  have hdeg : e.degree ≤ P.totalDegree := le_totalDegree he
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
  have hxr : |(x : ℝ)| ≤ (z : ℝ) := by exact_mod_cast hx
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_right₀ hz hdeg)) (abs_nonneg _)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxr _)
    (pow_nonneg (zero_le_one.trans hz) _)

/-- Bound the error mass *together with* the cost of dividing by H^r at the point. -/
private theorem runge_cost {F H U V : R} {b l : ℝ} {r : ℕ}
    (hb : 100 ≤ b) (hl : 1 ≤ l) (hr : (r:ℝ) ≤ b^5)
    (hf : coeffMass F ≤ Real.exp (b^5*l)) (hh : coeffMass H ≤ Real.exp (b^5*l))
    (hu : coeffMass U ≤ Real.exp (b^30*l)) (hv : coeffMass V ≤ Real.exp (b^30*l)) :
    coeffMass (H^r*U-F*V) * Real.exp (b^10*l)^r ≤ Real.exp (b^45*l) := by
  have hb1 : 1 ≤ b := by linarith
  have hl0 : 0 ≤ l := zero_le_one.trans hl
  let t := b^30*l
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb1) hl
  have ht' : 2 ≤ Real.exp t := by linarith only [ht, Real.add_one_le_exp t]
  have hc (k : ℕ) (hk : k ≤ 10) : Real.exp (b^k*l)^r ≤ Real.exp t := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hl0
    refine (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ b^k)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hb1 (by omega)
  have hf' : coeffMass F ≤ Real.exp t :=
    hf.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb1 (by decide : 5 ≤ 30)) hl0))
  have hh' : coeffMass (H^r) ≤ Real.exp t := (coeffMass_pow ..).trans
    ((pow_le_pow_left₀ (coeffMass_nonneg _) hh r).trans (hc 5 (by decide)))
  have hm : coeffMass (H^r*U-F*V) ≤ Real.exp t * Real.exp t + Real.exp t * Real.exp t :=
    (coeffMass_sub ..).trans (add_le_add
      ((coeffMass_mul ..).trans (mul_le_mul hh' hu (coeffMass_nonneg _) (Real.exp_pos _).le))
      ((coeffMass_mul ..).trans (mul_le_mul hf' hv (coeffMass_nonneg _) (Real.exp_pos _).le)))
  refine (mul_le_mul hm (hc 10 le_rfl) (by positivity) (by positivity)).trans ?_
  rw [← two_mul, mul_assoc]
  refine (mul_le_mul_of_nonneg_right ht' (by positivity :
    0 ≤ Real.exp t * Real.exp t * Real.exp t)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hbt : 4*t ≤ b^45*l := by
    unfold t
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (show 4 ≤ b by linarith) (by positivity : 0 ≤ b^30)).trans ?_) hl0
    rw [← pow_succ']
    exact pow_le_pow_right₀ hb1 (by decide : 31 ≤ 45)
  linarith

/-- A nonzero integral value of U would force growth of order z^(rh), but
the Runge remainder has strictly smaller total degree. -/
theorem runge_small {F H U V : R} {B h r : ℕ} {l : ℝ} {x z : ℤ}
    (hb : 100 ≤ B) (hl : 1 ≤ l) (hr : r ≤ B^5)
    (hf : coeffMass F ≤ Real.exp ((B:ℝ)^5*l)) (hh : coeffMass H ≤ Real.exp ((B:ℝ)^5*l))
    (hu : coeffMass U ≤ Real.exp ((B:ℝ)^30*l)) (hv : coeffMass V ≤ Real.exp ((B:ℝ)^30*l))
    (hx : |x| ≤ z) (hz : Real.exp ((B:ℝ)^45*l) < (z:ℝ))
    (he : eval ![x,z] F = 0) (hd : (H^r*U-F*V).totalDegree < r*h)
    (hlg : (z:ℝ)^h / Real.exp ((B:ℝ)^10*l) ≤ |(eval ![x,z] H:ℝ)|) :
    eval ![x,z] U = 0 := by
  by_contra hne
  let P := H^r*U-F*V
  let D := Real.exp ((B:ℝ)^10*l)
  have hD : 0 < D := Real.exp_pos _
  have hz1 : 1 ≤ (z:ℝ) := (Real.one_le_exp_iff.mpr (by positivity :
    0 ≤ (B:ℝ)^45*l)).trans hz.le
  have hz0 : 0 < (z:ℝ) := zero_lt_one.trans_le hz1
  have hc : coeffMass P * D^r < (z:ℝ) := lt_of_le_of_lt
    (runge_cost (by exact_mod_cast hb) hl (by exact_mod_cast hr) hf hh hu hv) hz
  have hu1 : 1 ≤ |(eval ![x,z] U : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have hlo : (z:ℝ)^(r*h) ≤ |(eval ![x,z] P : ℝ)| * D^r := by
    unfold P
    rw [map_sub, map_mul, map_pow, map_mul, he, zero_mul, sub_zero, Int.cast_mul,
      Int.cast_pow, abs_mul, abs_pow, Nat.mul_comm r h, pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg hz0.le h) ((div_le_iff₀ hD).mp hlg) r).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hu1) (by positivity)
  have hhi : |(eval ![x,z] P : ℝ)| * D^r < (z:ℝ)^(r*h) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (runge_eval_bound P hx hz1) (pow_nonneg hD.le r)) ?_
    rw [mul_right_comm]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hc (pow_pos hz0 _)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hz1 hd
  exact (not_lt_of_ge hlo) hhi

#print axioms runge_small

end
end Buchi.S2

