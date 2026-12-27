import RadicalVBasic

namespace Buchi.S2.Radical
open MvPolynomial

private lemma ad {a b : R3} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a+b).totalDegree ≤ n := (totalDegree_add a b).trans (max_le ha hb)

private lemma sb {a b : R3} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a-b).totalDegree ≤ n := (totalDegree_sub a b).trans (max_le ha hb)

private lemma mu {a b : R3} {n m : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ m) :
    (a*b).totalDegree ≤ n+m := (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

private lemma sq {a : R3} {n : ℕ} (ha : a.totalDegree ≤ n) :
    (a^2).totalDegree ≤ 2*n := (totalDegree_pow a 2).trans (Nat.mul_le_mul_left 2 ha)

private lemma sc (n : ℤ) {a : R3} {d : ℕ} (ha : a.totalDegree ≤ d) :
    (C n*a).totalDegree ≤ d := (totalDegree_mul _ _).trans (by rwa [totalDegree_C, zero_add])

theorem f_degree (i : ℕ) : (f i).totalDegree ≤ 2 := by
  exact ad (ad (sc _ (by simp)) (sc _ (by simp))) (by rw [totalDegree_C]; decide)

theorem q_degree (t i : ℕ) : (q t i).totalDegree ≤ 2 := sc _ (f_degree i)

theorem base_degree (t : ℕ) : (base t).totalDegree ≤ 2 := by
  exact sq (n := 1) (sb (sb (by simp) (by simp)) (sc _ (by simp)))

theorem eliminate_degree {a b c d : R3} (ha : a.totalDegree ≤ 2) (hb : b.totalDegree ≤ 2)
    (hc : c.totalDegree ≤ 2) (hd : d.totalDegree ≤ 2) :
    (eliminate a b c d).totalDegree ≤ 8 := by
  have h : (4:R3) = C (4:ℤ) := by norm_num [map_ofNat]
  have k : (64:R3) = C (64:ℤ) := by norm_num [map_ofNat]
  unfold eliminate
  rw [h,k]
  exact sb (sq (sb (sq (sb (ad ha hb) (ad hc hd))) (sc _ (ad (mu ha hb) (mu hc hd)))))
    (mu (sc _ (mu ha hb)) (mu hc hd))

theorem V_degree (t : ℕ) : (V t).totalDegree ≤ 8 :=
  eliminate_degree (base_degree t) (q_degree t 2) (q_degree t 3) (q_degree t 4)

#print axioms V_degree
end Buchi.S2.Radical
