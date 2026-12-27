import Mathlib
import Small
namespace Buchi.S10
variable (ι : Type) [Fintype ι]

private def slack (d : ℕ) : {u : ι → ℕ // ∑ i, u i ≤ d} ≃
    {v : Option ι → ℕ // ∑ i, v i = d} where
  toFun u := ⟨fun i => i.elim (d-∑ j, u.val j) u.val, by
    rw [Fintype.sum_option]; exact Nat.sub_add_cancel u.property⟩
  invFun v := ⟨fun i => v.val (some i), by
    have h := v.property
    rw [Fintype.sum_option] at h
    exact (Nat.le_add_left _ _).trans h.le⟩
  left_inv _ := rfl
  right_inv v := by
    apply Subtype.ext
    funext i
    cases i with
    | some => rfl
    | none =>
      have h := v.property
      rw [Fintype.sum_option] at h
      exact Nat.sub_eq_of_eq_add h.symm

theorem plain_card (d : ℕ) : Nat.card (small (fun _ : ι => 1) d) =
    (Fintype.card ι + d).choose d := by
  classical
  let e : small (fun _ : ι => 1) d ≃ {u : ι → ℕ // ∑ i, u i ≤ d} :=
    Finsupp.equivFunOnFinite.subtypeEquiv (by simp [Finsupp.weight_eq_sum])
  rw [Nat.card_congr (e.trans ((slack ι d).trans (Sym.equivNatSumOfFintype (Option ι) d).symm)),
    Nat.card_eq_fintype_card,Sym.card_sym_eq_choose,Fintype.card_option]
  congr 1
  omega

theorem plain_lower (d : ℕ) :
    (d+1)^(Fintype.card ι) ≤ (Fintype.card ι).factorial * Nat.card (small (fun _ : ι => 1) d) := by
  rw [plain_card, Nat.add_comm (Fintype.card ι), Nat.choose_symm_add, ← Nat.ascFactorial_eq_factorial_mul_choose]
  exact Nat.pow_succ_le_ascFactorial _ _

theorem plain_upper (d : ℕ) :
    (Fintype.card ι).factorial * Nat.card (small (fun _ : ι => 1) d) ≤
      (d + Fintype.card ι)^(Fintype.card ι) := by
  rw [plain_card, Nat.add_comm (Fintype.card ι), Nat.choose_symm_add,
    ← Nat.ascFactorial_eq_factorial_mul_choose]
  exact Nat.ascFactorial_le_pow_add _ _

#print axioms plain_card
end Buchi.S10
