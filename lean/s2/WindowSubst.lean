import Mathlib

open MvPolynomial
namespace Buchi.S2
noncomputable section
local notation "R" => MvPolynomial (Fin 2) ℤ

/-- Rewrite the two original coordinates in terms of the first two roots. -/
def windowSubst (P : R) : R := bind₁ ![X 0 ^ 2, X 1 ^ 2 - X 0 ^ 2 - 1] P

theorem eval_windowSubst (P : R) (x y : ℤ) :
    eval ![x,y] (windowSubst P) = eval ![x^2,y^2-x^2-1] P := by
  have he : (fun i : Fin 2 => eval ![x,y] (![X 0 ^ 2, X 1 ^ 2 - X 0 ^ 2 - 1] i : R)) =
      ![x^2,y^2-x^2-1] := by
    funext i
    fin_cases i <;> simp
  rw [windowSubst,hom_bind₁,he]
  have hi : (eval ![x,y]).comp (C : ℤ →+* R) = RingHom.id ℤ := by
    ext n
    simp
  rw [hi]
  rfl

private def shear : Fin 2 → R := ![X 0, X 1 - X 0 - 1]

private theorem window_factored (P : R) : windowSubst P = expand 2 (bind₁ shear P) := by
  have he : (fun i => expand 2 (shear i)) = ![X 0 ^ 2, X 1 ^ 2 - X 0 ^ 2 - 1] := by
    funext i
    fin_cases i <;> simp [shear]
  rw [windowSubst,expand_bind₁,he]

/-- Nonvanishing follows from a reversible shear and an injective doubling
of both exponents. -/
theorem windowSubst_ne_zero {P : R} (hp : P ≠ 0) : windowSubst P ≠ 0 := by
  let undo : Fin 2 → R := ![X 0, X 1 + X 0 + 1]
  have he : (fun i => bind₁ undo (shear i)) = X := by
    funext i
    fin_cases i <;> simp [shear,undo]
    ring
  rw [window_factored,expand_ne_zero (by decide : 0 < 2)]
  intro h
  have h' := congrArg (bind₁ undo) h
  rw [bind₁_bind₁,he,bind₁_X_left,AlgHom.id_apply,map_zero] at h'
  exact hp h'

private theorem shear_degree (i : Fin 2) : (shear i).totalDegree ≤ 1 := by
  fin_cases i
  · exact (totalDegree_X _).le
  · refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)

private theorem shear_totalDegree (P : R) : (bind₁ shear P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hd))
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (shear_degree i)).trans
    (Nat.mul_one _).le)

theorem windowSubst_degree (P : R) : (windowSubst P).totalDegree ≤ 2 * P.totalDegree := by
  rw [window_factored,totalDegree_expand,Nat.mul_comm 2]
  exact Nat.mul_le_mul_right _ (shear_totalDegree P)

#print axioms eval_windowSubst
#print axioms windowSubst_ne_zero
#print axioms windowSubst_degree
end
end Buchi.S2
