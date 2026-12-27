import ParamScaleCost
import ParamScaleRows

open Polynomial Buchi.S4 Buchi.S4.Window
noncomputable section
namespace Buchi.S3.Param

def polyD := 30 * B^3

def poulCost (l : ℝ) : ℝ :=
  3*10^7*(B:ℝ)^31*(Real.log 9 + (5*(B:ℝ)+4)*Real.log B + l)

/-- Primitive integral representative furnished by the projective
height bound. Any integral factor after cancellation is allowed. -/
def PoulakisFactor (l : ℝ) (P : ℤ[X]) : Prop :=
  ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ polyD ∧ P ∣ Q ∧
    ∀ i, |(Q.coeff i:ℝ)| ≤ Real.exp (poulCost l)

variable {l : ℝ} {P : ℤ[X]} {A : Fractions} {n : ℕ}

private theorem poulBudget (hl : 1 ≤ l) :
    (polyD:ℝ) + poulCost l ≤ (B:ℝ)^37*l := by
  have hB : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by decide)
  have h1 : (polyD:ℝ) + 3*10^7*(B:ℝ)^31*(9 + (5*(B:ℝ)+4)*B+1) ≤ (B:ℝ)^37 := by
    exact_mod_cast (show polyD + 3*10^7*B^31*(9+(5*B+4)*B+1) ≤ B^37 by decide)
  have h2 : Real.log 9 ≤ 9 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9)]
  have h3 : Real.log B ≤ B := by linarith [Real.log_le_sub_one_of_pos hB]
  unfold poulCost
  apply le_trans _ (mul_le_mul_of_nonneg_right h1 (by positivity))
  rw [add_mul (polyD:ℝ), mul_assoc (3*10^7*(B:ℝ)^31), add_mul _ 1, one_mul]
  refine add_le_add (le_mul_of_one_le_right (by positivity) hl)
    (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity))
  exact (add_le_add h2 (mul_le_mul_of_nonneg_left h3 (by positivity))).trans
    (le_mul_of_one_le_right (by positivity) hl)

theorem PoulakisFactor.cost (h : PoulakisFactor l P) (hl : 1 ≤ l) :
    Controlled P polyD ((B:ℝ)^37*l) := by
  obtain ⟨Q,hq,hd,hp,hc⟩ := h
  exact ((controlledOfCoeffs hd hc).factor hq hp).mono le_rfl (poulBudget hl)

structure RawBound (l : ℝ) (A : Fractions) : Prop where
  p : PoulakisFactor l A.p
  q : PoulakisFactor l A.q
  r : PoulakisFactor l A.r
  s : PoulakisFactor l A.s

theorem smallMat (hl : 1 ≤ l) (hA : RawBound l A) (hn : n ≤ B)
    (i : rows A n) (m : SampleIndex n) : smallEntry l (mat A n i m) := by
  refine ⟨(column A m).coeff i.val, rfl, ?_⟩
  have hp := (hA.p.cost hl).pow (m.val 0)
  have hq := (hA.q.cost hl).pow (n - m.val 0)
  have hr := (hA.r.cost hl).pow (m.val 1)
  have hs := (hA.s.cost hl).pow (n - m.val 1)
  have h := ((hp.mul hq).mul (hr.mul hs)).coeff i.val
  apply h.trans
  apply Real.exp_le_exp.mpr
  have h1 (i : Fin 2) : m.val i + (n - m.val i) = n :=
    Nat.add_sub_of_le (Nat.le_of_lt_succ ((indexEmbedding n m) i).isLt)
  simp only [← add_mul, ← Nat.cast_add, h1]
  have hc : ((n:ℝ)+n)*polyD + ((n:ℝ)+n)*(B:ℝ)^37 ≤ (B:ℝ)^39 := by
    have ht := Nat.add_le_add hn hn
    exact_mod_cast (Nat.add_le_add (Nat.mul_le_mul_right polyD ht)
      (Nat.mul_le_mul_right (B^37) ht)).trans
      (by decide : (B+B)*polyD+(B+B)*B^37 ≤ B^39)
  have h' := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ l)
  rw [add_mul] at h'
  push_cast
  linarith only [h', le_mul_of_one_le_right (show 0 ≤ ((n:ℝ)+n)*polyD by positivity) hl]

#print axioms smallMat
end Buchi.S3.Param
