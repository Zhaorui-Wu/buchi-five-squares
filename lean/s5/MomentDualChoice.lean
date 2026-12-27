import MomentDualTent

open Finset ZMod
namespace Buchi.S5.Dual
noncomputable section

variable {t : ℕ} [NeZero t] {l s : ℕ}

private theorem prod_switch {R S : Type} [CommMonoid S]
    (f : Fin l → R → S) (x y : R) (i : Fin l) :
    (∏ j, f j (if j = i then y else x)) = f i y * ∏ j ∈ univ.erase i, f j x := by
  rw [← mul_prod_erase _ _ (mem_univ i), ite_eq_left rfl]
  congr 1
  exact prod_congr rfl (fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1])

def loss (s : ℕ) (z a : Fin l → ℤ) (u : ZMod t) (i : Fin l) : ℝ :=
  ((s:ℝ)*‖1-stdAddChar (wave z a u i)‖)^2

def mass (s : ℕ) (z a : Fin l → ℤ) (u : ZMod t) : ℝ :=
  ‖∏ i, pulse (win s) (wave z a u i)‖^2

theorem coordinate {z : Fin l → ℤ} (h : NoShort t s z) (hs : 0 < s)
    (a : Fin l → ℤ) (i : Fin l) :
    (∑ u : ZMod t, loss s z a u i * mass s z a u) ≤
      24 * ∑ u : ZMod t, mass s z a u := by
  let w (j : Fin l) := if j = i then diff s else win s
  have e (u : ZMod t) :
      (∏ j, pulse (w j) (wave z a u j)) =
        (1 - stdAddChar (wave z a u i)) * ∏ j, pulse (win s) (wave z a u j) := by
    rw [prod_switch (fun j v => pulse v (wave z a u j)) (win s) (diff s) i,
      pulse_diff, mul_assoc, ← mul_prod_erase _ (fun j => pulse (win s) (wave z a u j)) (mem_univ i)]
  have ew := tensor_mean h a w
  change _ = (t:ℝ) * ∏ j, power (w j) at ew
  rw [prod_switch (fun _ v => power v) (win s) (diff s) i] at ew
  have ew' := tensor_mean h a (fun _ => win s)
  change (∑ u : ZMod t, mass s z a u) = (t:ℝ) * ∏ _j : Fin l, power (win s) at ew'
  rw [← mul_prod_erase _ _ (mem_univ i)] at ew'
  calc
    _ = (s:ℝ)^2 * ∑ u : ZMod t, ‖∏ j, pulse (w j) (wave z a u j)‖^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro u _
      rw [e, norm_mul]
      simp only [mass, loss, mul_pow, mul_assoc]
    _ ≤ _ := by
      rw [ew, ew']
      have hn : 0 ≤ (t:ℝ) * ∏ _j ∈ univ.erase i, power (win s) :=
        mul_nonneg (by positivity) (prod_nonneg (fun _ _ => (win_pos hs).le))
      linarith only [mul_le_mul_of_nonneg_right (diff_upper hs) hn]

theorem close_point {z : Fin l → ℤ} (h : NoShort t s z) (hl : 0 < l) (hs : 0 < s)
    (a : Fin l → ℤ) :
    ∃ u : ZMod t, ∀ i, (s:ℝ)*‖1-stdAddChar (wave z a u i)‖ ≤ 8*l := by
  let err (u : ZMod t) := ∑ i, loss s z a u i
  obtain ⟨u, _, hu⟩ := exists_min_image univ err univ_nonempty
  have ht : 0 < ∑ v : ZMod t, mass s z a v := by
    unfold mass
    rw [tensor_mean h a (fun _ => win s)]
    exact mul_pos (Nat.cast_pos.mpr (NeZero.pos t)) (prod_pos (fun _ _ => win_pos hs))
  have he : err u ≤ 24 * l := by
    apply le_of_mul_le_mul_right _ ht
    calc
      _ = ∑ v : ZMod t, err u * mass s z a v := mul_sum _ _ _
      _ ≤ ∑ v : ZMod t, err v * mass s z a v := sum_le_sum (fun v hv =>
        mul_le_mul_of_nonneg_right (hu v hv) (sq_nonneg _))
      _ = ∑ i, ∑ v : ZMod t, loss s z a v i * mass s z a v := by
        simp_rw [err, sum_mul]
        rw [sum_comm]
      _ ≤ ∑ _i : Fin l, 24 * ∑ v : ZMod t, mass s z a v :=
        sum_le_sum (fun i _ => coordinate h hs a i)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine ⟨u, fun i => ?_⟩
  have hi : loss s z a u i ≤ err u := single_le_sum (f := loss s z a u)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  unfold loss at hi
  nlinarith [hi.trans he]

#print axioms close_point
end
end Buchi.S5.Dual
