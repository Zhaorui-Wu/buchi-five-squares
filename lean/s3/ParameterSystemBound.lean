import ParameterSystem

namespace Buchi.S3
noncomputable section
open Matrix

variable {n m ι : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem parameter_row_sum {H R : ℝ} (hH : 0 ≤ H)
    (u v : n → ℤ) (hu : ∀ i, |(u i:ℝ)| ≤ H) (hv : ∀ i, |(v i:ℝ)| ≤ R) :
    |((∑ i, u i * v i : ℤ) : ℝ)| ≤ Fintype.card n * (H * R) := by
  rw [Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ : n, H * R := by
      apply Finset.sum_le_sum
      intro i _
      rw [Int.cast_mul,abs_mul]
      exact mul_le_mul (hu i) (hv i) (abs_nonneg _) hH
    _ = _ := by simp

/-- There are at most 2n products of entries in a non-trace equation. -/
theorem parameterSystem_bound (M : Matrix m (n × n) ℤ) (V : ι → n × n → ℤ)
    {H R : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hM : ∀ r p, |(M r p:ℝ)| ≤ H) (hV : ∀ i p, |(V i p:ℝ)| ≤ R)
    (r : Option (ι × m)) (p : n × n) :
    |(parameterSystem M V r p:ℝ)| ≤ 1 + 2*(Fintype.card n:ℝ)*H*R := by
  rcases r with _|⟨i,s⟩
  · have h : 0 ≤ 2*(Fintype.card n:ℝ)*H*R := by positivity
    simp only [parameterSystem,Matrix.of_apply]
    split <;> simp <;> linarith
  · change |((parameterRow M (V i) s p : ℤ) : ℝ)| ≤ _
    rw [parameterRow,Int.cast_add]
    apply (abs_add_le ..).trans
    refine (add_le_add (parameter_row_sum hH (fun u => M s (p.1,u)) (fun u => V i (p.2,u))
        (fun _ => hM _ _) (fun _ => hV _ _))
      (parameter_row_sum hH (fun u => M s (u,p.1)) (fun u => V i (u,p.2))
        (fun _ => hM _ _) (fun _ => hV _ _))).trans ?_
    linarith

private theorem parameterAbsorb {B N : ℕ} {l : ℝ}
    (hB : 8 ≤ B) (hl : 1 ≤ l) (hn : N ≤ B+1) :
    1 + 2*(N:ℝ)*Real.exp ((B:ℝ)^20*l)*Real.exp ((B:ℝ)^23*l) ≤
      Real.exp ((B:ℝ)^24*l) := by
  have hb : (8:ℝ) ≤ B := by exact_mod_cast hB
  have hb₁ : (1:ℝ) ≤ B := by linarith
  have hn' : (N:ℝ) ≤ (B:ℝ)+1 := by exact_mod_cast hn
  let H := Real.exp ((B:ℝ)^20*l)
  let R := Real.exp ((B:ℝ)^23*l)
  have hH : 1 ≤ H := Real.one_le_exp (by positivity)
  have hR : 1 ≤ R := Real.one_le_exp (by positivity)
  have hHR : 1 ≤ H*R := one_le_mul_of_one_le_of_one_le hH hR
  have h20 : (B:ℝ)^20*l ≤ (B:ℝ)^23*l :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb₁ (by decide)) (by linarith)
  have h1 : (B:ℝ) ≤ (B:ℝ)^23*l :=
    (le_self_pow₀ hb₁ (by decide : (23:ℕ) ≠ 0)).trans (le_mul_of_one_le_right (by positivity) hl)
  change 1 + 2*(N:ℝ)*H*R ≤ _
  calc
    _ ≤ (1+2*(N:ℝ)) * (H*R) := by nlinarith only [hHR]
    _ ≤ Real.exp (B:ℝ)^2 * (H*R) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      apply le_trans _ (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (B:ℝ)) 2)
      nlinarith
    _ ≤ _ := by
      unfold H R
      rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,
        show (B:ℝ)^24 = (B:ℝ)^23 * B by ring]
      have hpos : 0 ≤ (B:ℝ)^23*l := by positivity
      nlinarith only [h20,h1,hpos,mul_le_mul_of_nonneg_right hb hpos]

theorem parameterSystem_cost (M : Matrix m (n × n) ℤ) (V : ι → n × n → ℤ)
    {B : ℕ} {l : ℝ} (hB : 8 ≤ B) (hl : 1 ≤ l) (hn : Fintype.card n ≤ B+1)
    (hM : ∀ r p, |(M r p:ℝ)| ≤ Real.exp ((B:ℝ)^20*l))
    (hV : ∀ i p, |(V i p:ℝ)| ≤ Real.exp ((B:ℝ)^23*l))
    (r : Option (ι × m)) (p : n × n) :
    |(parameterSystem M V r p:ℝ)| ≤ Real.exp ((B:ℝ)^24*l) :=
  (parameterSystem_bound M V (Real.exp_pos _).le (Real.exp_pos _).le hM hV r p).trans
    (parameterAbsorb hB hl hn)

#print axioms parameterSystem_cost
end
end Buchi.S3
