import InputShift

open Polynomial Buchi.S4.Window
namespace Buchi.S5.Input
noncomputable section
local notation "D" => Buchi.S10.degreeCap

private theorem polyWitness {n : ℕ} (b : Fin (n+1) → ℤ) (z : ℤ) (B : ℝ) (hp : 0 ≤ B)
    (hb : ∀ i, |(b i : ℝ)| ≤ B) (hne : ¬ ∀ i, b i = 0) :
    ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ n ∧ (∀ j, |(P.coeff j : ℝ)| ≤ B) ∧
      P.eval z = ∑ i, b i*z^i.val := by
  let P : ℤ[X] := ∑ i : Fin (n+1), monomial i.val (b i)
  have hd : P.natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)
  have hc (i : Fin (n+1)) : P.coeff i.val = b i := by
    unfold P
    rw [finsetSum_coeff,Finset.sum_eq_single i]
    · rw [coeff_monomial_same]
    · intro i' _ hne
      exact coeff_monomial_of_ne _ (fun h => hne (Fin.ext h.symm))
    · simp
  refine ⟨P,fun h => hne fun i => by rw [← hc i,h,coeff_zero],hd,?_,?_⟩
  · intro j
    by_cases hj : j ≤ n
    · rw [hc ⟨j,Nat.lt_succ_of_le hj⟩]
      exact hb _
    rw [coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero, abs_zero]
    exact hp
  · simp only [P,eval_finsetSum,eval_monomial]

theorem all_bad (hp : Buchi.S11.Source06.PrimeBudget) {Y : Roots} {H : ℕ}
    (hY : RootBounds Y H) (hT : T Y ≠ 4) (hH : tower 216 ≤ H)
    (i : Fin (24*M)) :
    ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ 2*D ∧
      (∀ j, |(P.coeff j : ℝ)| ≤ Real.exp (4*c*Real.log H)) ∧
      T Y - ((i.val:ℤ)+1) ∣ P.eval (S Y) := by
  have h : ¬ CleanShift Y (Real.log H) (i.val+1) := clean_excludes hp hY hT hH (i := i.val+1) (by omega) i.isLt
  unfold CleanShift at h
  push Not at h
  obtain ⟨b,hb,hd,j,hj⟩ := h
  have he : (Buchi.S11.invC:ℝ)⁻¹ = c := by
    rw [Buchi.S11.invC_eq,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  rw [he] at hb
  obtain ⟨P,hn,hdeg,hc,hev⟩ := polyWitness b (S Y) _ (Real.exp_pos _).le hb (fun e => hj (e j))
  refine ⟨P,hn,hdeg,hc,?_⟩
  rw [hev]
  simpa only [Nat.cast_add,Nat.cast_one] using hd

#print axioms all_bad
end
end Buchi.S5.Input
