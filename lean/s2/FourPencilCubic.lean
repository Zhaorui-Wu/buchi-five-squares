import FourPlaneNorm

/-! The pencil through a signed lift is on the same plane cubic even
after removing an arbitrary common series factor. -/
open PowerSeries
namespace Buchi.S2.FourKind
open FourBranch
noncomputable section
variable {K : Type} [Field K] [CharZero K] {r : FourKind}
  {u v w x y : K⟦X⟧}

theorem Lift.squares (hl : Lift r u v w x y) :
    w^2 - u^2 = r.j*(v^2-u^2) ∧ 1-u^2 = r.last*(v^2-u^2) := by
  let : CharZero K⟦X⟧ := ⟨fun m n h => Nat.cast_injective (R := K)
    (by simpa using congrArg PowerSeries.constantCoeff h)⟩
  have hv := hl.hv
  have hw := hl.hw
  rw [hl.hx] at hv hw
  have hb : 1-u^2 = r.last*(v^2-u^2) := by
    apply mul_left_cancel₀ (show (r.c : K⟦X⟧) ≠ 0 by cases r <;> norm_num [c])
    cases r <;> simp only [k,c,last,Nat.cast_ofNat,Nat.cast_one] at hv ⊢ <;>
      linear_combination -hv
  refine ⟨?_,hb⟩
  apply mul_left_cancel₀ (show (r.k:K⟦X⟧)+r.e ≠ 0 by cases r <;> norm_num [k,e])
  cases r <;> simp only [k,e,j,last,Nat.cast_ofNat] at hb hw ⊢
  · linear_combination hw + 4*hb
  · linear_combination hw + 9*hb
  · linear_combination hw + 6*hb

omit [CharZero K] in
private theorem root_sign_sq (s : Bool) (f : K⟦X⟧) : (rootSign s f)^2 = f^2 := by
  cases s <;> simp [rootSign]

theorem Lift.window (hl : Lift r u v w x y) (a b c d : Mark)
    (hw : FourWindow r a.1 b.1 c.1 d.1) :
    ∃ t : K⟦X⟧,
      (rootSign b.2 v)^2 - (rootSign a.2 u)^2 = stepR a b * t ∧
      (rootSign c.2 w)^2 - (rootSign a.2 u)^2 = stepR a c * t ∧
      (rootSign d.2 (1:K⟦X⟧))^2 - (rootSign a.2 u)^2 = stepR a d * t := by
  obtain ⟨h₁,h₂⟩ := hl.squares
  rcases hw with ⟨hb,hc,hd⟩|⟨hb,hc,hd⟩
  · exact ⟨v^2-u^2,by simp [root_sign_sq,stepR,hb,hc,hd,h₁,h₂]⟩
  refine ⟨-(v^2-u^2),?_⟩
  simp only [root_sign_sq,one_pow,h₁,h₂,stepR]
  refine ⟨?_,?_,?_⟩
  · rw [hb,Nat.cast_add,Nat.cast_one]; ring
  · rw [hc,Nat.cast_add]; ring
  · rw [hd,Nat.cast_add]; ring

omit [CharZero K] in
private theorem cubic_difference (a b c d : Mark) (U V W Z t : K⟦X⟧)
    (hb : V^2-U^2 = stepR a b*t) (hc : W^2-U^2 = stepR a c*t)
    (hd : Z^2-U^2 = stepR a d*t) : cubicForm a b c d (V-U) (W-U) (Z-U) = 0 := by
  unfold cubicForm
  linear_combination
    (stepR a c*(Z-U)-stepR a d*(W-U))*hb +
    (stepR a d*(V-U)-stepR a b*(Z-U))*hc +
    (stepR a b*(W-U)-stepR a c*(V-U))*hd

theorem Lift.cubic (hl : Lift r u v w x y) (a b c d : Mark)
    (hw : FourWindow r a.1 b.1 c.1 d.1) (h : ℕ) (A B D : K⟦X⟧)
    (he : inPencil 0 a.2 b.2 c.2 d.2 u v w = ![X^h * A, X^h * B, X^h * D]) :
    cubicForm a b c d A B D = 0 := by
  obtain ⟨t,hb,hc,hd⟩ := hl.window a b c d hw
  have H := cubic_difference a b c d _ _ _ _ t hb hc hd
  have h₁ := congrFun he 0
  have h₂ := congrFun he 1
  have h₃ := congrFun he 2
  simp [inPencil] at h₁ h₂ h₃
  rw [h₁,h₂,h₃] at H
  apply mul_left_cancel₀ (pow_ne_zero 3 (pow_ne_zero h (X_ne_zero (R := K))))
  rw [mul_zero,← H]
  unfold cubicForm
  ring

#print axioms Lift.cubic
end
end Buchi.S2.FourKind
