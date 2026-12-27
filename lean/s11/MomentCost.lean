import MomentRows

open Polynomial
namespace Buchi.S11

variable {k S A : Type} [Field k] [CommRing S] [Algebra k S] {D : ℕ}
  [CommSemiring A] [LinearOrder A] [IsStrictOrderedRing A]

/-- A common interface for real costs and natural-number degree bounds. -/
structure CostBound (k : Type) [Field k] [Algebra k S] (w : S → A) : Prop where
  add_le : ∀ x y, w (x+y) ≤ max (w x) (w y)
  mul_le : ∀ x y, w (x*y) ≤ w x + w y
  zero_le : w 0 ≤ 0
  one_le : w 1 ≤ 0
  scalar_le : ∀ b : k, w (algebraMap k S b) ≤ 0

namespace CostBound

theorem of_scale (σ : S →+* S[X])
    (hσ : ∀ b : k, (σ (algebraMap k S b)).natDegree ≤ 0) :
    CostBound k (fun z => (σ z).natDegree) where
  add_le x y := by rw [map_add]; exact natDegree_add_le _ _
  mul_le x y := by rw [map_mul]; exact natDegree_mul_le
  zero_le := by simp
  one_le := by simp
  scalar_le := hσ

variable {w : S → A} (hw : CostBound k w)
include hw

theorem nonneg (x : S) : 0 ≤ w x := by
  have h := hw.mul_le 0 x
  rw [zero_mul] at h
  exact le_of_add_le_add_left ((add_zero (w 0)).le.trans h)

omit [IsStrictOrderedRing A] in
theorem sum_le {ι : Type} (t : Finset ι) (f : ι → S) {B : A} (hb : 0 ≤ B)
    (hf : ∀ i ∈ t, w (f i) ≤ B) : w (∑ i ∈ t, f i) ≤ B := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hw.zero_le.trans hb
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hw.add_le _ _).trans (max_le (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))))

theorem pow_le {x : S} {B : A} (n : ℕ) (hx : w x ≤ B) : w (x^n) ≤ n*B := by
  induction n with
  | zero => simpa using hw.one_le
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (hw.mul_le _ _).trans (add_le_add ih hx)

theorem plane_le (ι : k[X][X] →+* S) (Q : k[X][X]) (R : ℕ) (P : A)
    (hι : ∀ b : k, ι (C (C b)) = algebraMap k S b)
    (hx : w (ι (C X)) ≤ P) (hy : w (ι X) ≤ P)
    (hQ : ∀ i ∈ Q.support, (Q.coeff i).natDegree + i ≤ R) : w (ι Q) ≤ R*P := by
  have hp := (hw.nonneg _).trans hx
  have hinner (f : k[X]) : w (ι (C f)) ≤ f.natDegree*P := by
    conv_lhs => rw [f.as_sum_support_C_mul_X_pow, map_sum, map_sum]
    apply hw.sum_le _ _ (mul_nonneg (Nat.cast_nonneg _) hp)
    intro j hj
    rw [map_mul, map_mul, hι, map_pow, map_pow]
    have h := le_natDegree_of_ne_zero (mem_support_iff.mp hj)
    exact (hw.mul_le _ _).trans ((add_le_add (hw.scalar_le _) (hw.pow_le j hx)).trans
      (by rw [zero_add]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hp))
  rw [Q.as_sum_support_C_mul_X_pow, map_sum]
  apply hw.sum_le _ _ (mul_nonneg (Nat.cast_nonneg _) hp)
  intro i hi
  rw [map_mul, map_pow]
  refine (hw.mul_le _ _).trans ((add_le_add (hinner _) (hw.pow_le i hy)).trans ?_)
  rw [← add_mul, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hQ i hi)) hp

end CostBound

/-- Bound the product before expanding the moment identity. For degree
estimates take A = ℕ, with P the degree of a powered label. -/
theorem moment_cost_bound (w : S → A) (hw : CostBound k w) (ι : k[X][X] →+* S)
    (lam : Fin (D+1) → k) (V : ℕ → S) (r : Fin (D+1)) (Q : k[X][X])
    (N R : ℕ) (M P : A)
    (hι : ∀ b : k, ι (C (C b)) = algebraMap k S b)
    (hx : w (ι (C X)) ≤ P) (hy : w (ι X) ≤ P)
    (hV : ∀ j ≤ 2*D, w (V j) ≤ M)
    (hQ : ∀ i ∈ Q.support, (Q.coeff i).natDegree+i < R) :
    w (momentRow lam V r.val ^ N * ι Q) ≤ N*M + R*P := by
  have hr : w (momentRow lam V r.val) ≤ M := by
    unfold momentRow
    apply hw.sum_le _ _ ((hw.nonneg _).trans (hV 0 (Nat.zero_le _)))
    intro j _
    exact (hw.mul_le _ _).trans ((add_le_add (hw.scalar_le _) (hV (r.val+j.val)
      (by omega))).trans (by rw [zero_add]))
  exact (hw.mul_le _ _).trans (add_le_add (hw.pow_le N hr)
    (hw.plane_le ι Q R P hι hx hy (fun i hi => (hQ i hi).le)))

theorem moment_product_degree (σ : S →+* S[X]) (ι : k[X][X] →+* S)
    (lam : Fin (D+1) → k) (V : ℕ → S) (r : Fin (D+1)) (Q : k[X][X])
    (N R P : ℕ) (hσ : ∀ b : k, (σ (algebraMap k S b)).natDegree ≤ 0)
    (hι : ∀ b : k, ι (C (C b)) = algebraMap k S b)
    (hx : (σ (ι (C X))).natDegree ≤ P) (hy : (σ (ι X)).natDegree ≤ P)
    (hV : ∀ j ≤ 2*D, (σ (V j)).natDegree ≤ P)
    (hQ : ∀ i ∈ Q.support, (Q.coeff i).natDegree+i < R) :
    (σ (momentRow lam V r.val ^ N * ι Q)).natDegree ≤ (N+R)*P := by
  simpa only [Nat.cast_id, add_mul] using
    moment_cost_bound _ (CostBound.of_scale σ hσ) ι lam V r Q N R P P hι hx hy hV hQ

theorem moment_cost (w : S → ℝ) (hw : CostBound k w) (ι : k[X][X] →+* S)
    (lam : Fin (D+1) → k) (V : ℕ → S) (r : Fin (D+1)) (Q : k[X][X])
    (N R : ℕ) (wT c : ℝ) (hc : 0 ≤ c)
    (hι : ∀ b : k, ι (C (C b)) = algebraMap k S b)
    (hx : w (ι (C X)) ≤ 2) (hy : w (ι X) ≤ 2)
    (hV : ∀ j ≤ 2*D, w (V j) ≤ wT-2*c)
    (hQ : ∀ i ∈ Q.support, (Q.coeff i).natDegree+i < R) :
    w (momentRow lam V r.val ^ N * ι Q) ≤ N*(wT-c) + 4*(R:ℝ)^2 := by
  refine (moment_cost_bound w hw ι lam V r Q N R (wT-2*c) 2 hι hx hy hV hQ).trans ?_
  apply add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  rcases Nat.eq_zero_or_pos R with h|h
  · simp [h]
  · have hr : 1 ≤ (R:ℝ) := by exact_mod_cast h
    nlinarith

#print axioms CostBound.of_scale
#print axioms moment_cost_bound
#print axioms moment_product_degree
#print axioms moment_cost
end Buchi.S11
