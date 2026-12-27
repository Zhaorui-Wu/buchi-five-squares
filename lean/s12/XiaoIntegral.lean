import XiaoRows
import XiaoPositive

/-! Consequences for the original ten columns in the order of (7.1).
We use the corrected coefficient matrix throughout. The positive integral
vector only solves the linear system, not the factorization constraints. -/

open Matrix
namespace Buchi.Xiao.Params
noncomputable section

/-- This includes the two minors obtained by removing the first row
and either column zero or column one. -/
theorem corrected_delete {K : Type} [Field K] [CharZero K] (p : Params K)
    (s : Fin 5 → K) (hs : s 0 ≠ 0) (ht : s 1 ≠ 0) (i j : Fin 10) :
    ((p.corrected s).submatrix i.succAbove j.succAbove).det = 0 :=
  p.corrected_minor s hs ht (by decide : 7 < 9) _ _

/-- Positive rational multipliers on all six non-adjacent pairs. -/
def Positive (p : Params ℚ) : Prop :=
  0 < p.β₁ ∧ 0 < p.β₂ ∧ 0 < p.β₃ ∧ 0 < p.δ₁ ∧ 0 < p.δ₂ ∧ 0 < p.γ

theorem corrected_integral (p : Params ℚ) (s : Fin 5 → ℚ)
    (hp : p.Positive) (hs : ∀ i, 0 < s i) :
    ∃ z : Fin 10 → ℤ, (∀ i, 0 < z i) ∧ p.corrected s *ᵥ (fun i => (z i : ℚ)) = 0 := by
  obtain ⟨hb,hc,hd,he,hf,hg⟩ := hp
  let h : Fin 5 → ℚ :=
    ![s 0*p.δ₁*p.γ/(12*p.β₁), s 1*p.δ₂/(3*p.β₂), s 2/(p.β₁*p.β₃),
      s 3*p.δ₁/(3*p.β₂), s 4*p.δ₂*p.γ/(12*p.β₃)]
  let q : Fin 10 → ℚ :=
    ![1,p.β₁,3/p.δ₁,4/p.γ,1,p.β₂,3/p.δ₂,1,p.β₃,1]
  have hh : ∀ i, 0 < h i := by
    intro i
    have hi := hs i
    fin_cases i <;> simp [h] at hi ⊢ <;> positivity
  have hq : ∀ i, 0 < q i := by
    intro i
    fin_cases i <;> simp [q] <;> positivity
  have hhat_eq : p.hhat s = signedH h := by
    funext i
    fin_cases i <;> norm_num [hhat,signedH,h] <;> ring
  obtain ⟨z,hz,hm⟩ := integral_kernel hh hq
  let perm : Fin 10 → Fin 10 := ![0,1,4,9,2,5,8,7,6,3]
  refine ⟨fun i => z (perm i), fun i => hz _, ?_⟩
  have heq : p.change (fun i => (z (perm i) : ℚ)) = (fun i => q i * z i) := by
    rw [change_apply]
    funext i
    fin_cases i <;> simp [toSkew,perm,q]
  rw [corrected_kernel, hhat_eq, heq]
  exact hm

#print axioms corrected_delete
#print axioms corrected_integral
end
end Buchi.Xiao.Params
