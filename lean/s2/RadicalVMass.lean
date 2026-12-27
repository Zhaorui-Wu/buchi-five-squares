import RadicalVBasic
import WindowMassBasic

namespace Buchi.S2.Radical
open MvPolynomial

private lemma massC (n : ℤ) : coeffMass (C n : R3) = |(n:ℝ)| := by
  rw [C_apply, coeffMass_monomial]

private lemma massX (i : Fin 3) : coeffMass (X i : R3) ≤ 1 := by
  rw [X, coeffMass_monomial, Int.cast_one, abs_one]

private lemma adM {a b : R3} {u v : ℝ} (ha : coeffMass a ≤ u) (hb : coeffMass b ≤ v) :
    coeffMass (a+b) ≤ u+v := by
  refine le_trans ?_ (add_le_add ha hb)
  refine le_trans ?_ (add_le_add (coeffMass_on a (a+b).support) (coeffMass_on b (a+b).support))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  simpa using abs_add_le (a.coeff e : ℝ) (b.coeff e : ℝ)

private lemma sbM {a b : R3} {u v : ℝ} (ha : coeffMass a ≤ u) (hb : coeffMass b ≤ v) :
    coeffMass (a-b) ≤ u+v := (coeffMass_sub a b).trans (add_le_add ha hb)

private lemma muM {a b : R3} {u v : ℝ} (ha : coeffMass a ≤ u) (hb : coeffMass b ≤ v) :
    coeffMass (a*b) ≤ u*v := (coeffMass_mul a b).trans
  (mul_le_mul ha hb (coeffMass_nonneg b) ((coeffMass_nonneg a).trans ha))

private lemma sqM {a : R3} {u : ℝ} (ha : coeffMass a ≤ u) :
    coeffMass (a^2) ≤ u^2 := (coeffMass_pow a 2).trans
  (pow_le_pow_left₀ (coeffMass_nonneg _) ha 2)

theorem f_mass (i : ℕ) (h2 : 2 ≤ i) (h4 : i ≤ 4) : coeffMass (f i) ≤ 19 := by
  have e := adM (adM (muM (massC (1-(i:ℤ))).le (sqM (massX 0)))
    (muM (massC (i:ℤ)).le (sqM (massX 1)))) (massC ((i:ℤ)*(i-1:ℤ))).le
  apply e.trans
  interval_cases i <;> norm_num

theorem q_mass {t U : ℕ} (ht : 1 ≤ t) (hu : t ≤ U) (i : ℕ) (h2 : 2 ≤ i) (h4 : i ≤ 4) :
    coeffMass (q t i) ≤ 19*((U:ℝ)^4)^2 := by
  apply (muM (massC (((t:ℤ)^i)^2)).le (f_mass i h2 h4)).trans
  push_cast
  rw [abs_of_nonneg (sq_nonneg _), mul_comm _ (19:ℝ)]
  have e : (t:ℝ)^i ≤ (U:ℝ)^4 :=
    (pow_le_pow_right₀ (show (1:ℝ) ≤ t by exact_mod_cast ht) h4).trans
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e _) (by norm_num)

theorem base_mass {t U : ℕ} (ht : 1 ≤ t) (hu : t ≤ U) :
    coeffMass (base t) ≤ 19*((U:ℝ)^4)^2 := by
  apply (sqM (sbM (sbM (massX 2) (massX 0)) (muM (massC t).le (massX 1)))).trans
  have hh : (1:ℝ) ≤ t := by exact_mod_cast ht
  have eh : (t:ℝ) ≤ (U:ℝ)^4 := by
    apply (show (t:ℝ) ≤ (U:ℝ) by exact_mod_cast hu).trans
    exact le_self_pow₀ (by exact_mod_cast ht.trans hu) (by decide)
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  refine (pow_le_pow_left₀ (by positivity) (show (1:ℝ)+1+t*1 ≤ 3*(U:ℝ)^4 by linarith) 2).trans ?_
  nlinarith [sq_nonneg ((U:ℝ)^4)]

theorem eliminate_mass {a b c d : R3} {L : ℝ} (hL : 0 ≤ L)
    (ha : coeffMass a ≤ 19*L^2) (hb : coeffMass b ≤ 19*L^2)
    (hc : coeffMass c ≤ 19*L^2) (hd : coeffMass d ≤ 19*L^2) :
    coeffMass (eliminate a b c d) ≤ (1+17*L)^8 := by
  have h4 : coeffMass (4:R3) ≤ 4 := by
    rw [show (4:R3) = C (4:ℤ) by norm_num [map_ofNat], massC]
    norm_num
  have h64 : coeffMass (64:R3) ≤ 64 := by
    rw [show (64:R3) = C (64:ℤ) by norm_num [map_ofNat], massC]
    norm_num
  have e := sbM (sqM (sbM (sqM (sbM (adM ha hb) (adM hc hd)))
    (muM h4 (adM (muM ha hb) (muM hc hd))))) (muM (muM h64 (muM ha hb)) (muM hc hd))
  refine e.trans (le_trans ?_ (pow_le_pow_left₀ (show 0 ≤ 17*L by positivity)
    (show 17*L ≤ 1+17*L by linarith) 8))
  linarith only [show 0 ≤ L^8 by positivity]

theorem V_mass {t U : ℕ} (ht : 1 ≤ t) (hu : t ≤ U) :
    coeffMass (V t) ≤ (1+17*(U:ℝ)^4)^8 :=
  eliminate_mass (by positivity) (base_mass ht hu) (q_mass ht hu 2 le_rfl (by decide))
    (q_mass ht hu 3 (by decide) (by decide)) (q_mass ht hu 4 (by decide) le_rfl)

#print axioms V_mass
end Buchi.S2.Radical
