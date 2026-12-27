import Mathlib

/-! The matrix of Xiao (7.1), with the two parameters interchanged
in rows seven and eight as in the appendix. We keep the order of the
original rows and columns. Positivity is not needed for this step. -/

namespace Buchi.Xiao
noncomputable section

structure Params (K : Type) [Field K] where
  β₁ : K
  β₂ : K
  β₃ : K
  δ₁ : K
  δ₂ : K
  γ : K
  hβ₁ : β₁ ≠ 0
  hβ₂ : β₂ ≠ 0
  hβ₃ : β₃ ≠ 0
  hδ₁ : δ₁ ≠ 0
  hδ₂ : δ₂ ≠ 0
  hγ : γ ≠ 0

namespace Params
variable {K : Type} [Field K] (p : Params K)

/-- Singleton variables s at marks 0,1,2,3,4 are the folded variables
t₁,t₂,t₄,t₈,t₁₅. Columns are t₃,t₅,t₆,t₇,t₉,t₁₀,t₁₁,t₁₂,t₁₃,t₁₄,
that is, the pairs 01,02,12,34,03,13,24,23,14,04 in that order. -/
def corrected (s : Fin 5 → K) : Matrix (Fin 10) (Fin 10) K :=
  !![0,0,0,0,0,0,-s 2,0,2*p.β₁/p.β₂*s 1,-p.δ₁*s 0;
     0,0,0,p.δ₁*s 3,0,0,-2*p.β₂/p.β₁*s 2,0,s 1,0;
     -p.δ₂*s 1,2*p.β₂/p.β₃*s 2,0,0,-s 3,0,0,0,0,0;
     0,s 2,0,0,-2*p.β₃/p.β₂*s 3,0,0,0,0,p.δ₂*s 4;
     0,0,0,0,p.γ*s 0,-p.β₁*p.δ₂*s 1,0,2/p.β₃*s 2,0,0;
     0,0,0,p.γ*s 4,0,p.β₃*s 1,0,-6/(p.δ₂*p.β₁)*s 2,0,0;
     p.γ*s 0,0,-6/(p.δ₁*p.β₃)*s 2,0,0,p.β₁*s 3,0,0,0,0;
     0,0,2/p.β₁*s 2,0,0,-p.β₃*p.δ₁*s 3,0,0,p.γ*s 4,0;
     0,-p.β₂*p.γ*s 0,3*p.δ₂/p.δ₁*s 1,0,0,0,0,-s 3,0,0;
     0,0,s 1,0,0,0,p.β₂*p.γ*s 4,-3*p.δ₁/p.δ₂*s 3,0,0]

/-- The signed singleton weights, expanding all four factors in
each denominator. -/
def hhat (s : Fin 5 → K) : Fin 5 → K :=
  ![s 0*p.δ₁*p.γ/(12*p.β₁), -s 1*p.δ₂/(3*p.β₂), s 2/(p.β₁*p.β₃),
    -s 3*p.δ₁/(3*p.β₂), s 4*p.δ₂*p.γ/(12*p.β₃)]

/-- The upper triangular entries qᵢⱼ t_{ij}, reordered lexicographically. -/
def toSkew (x : Fin 10 → K) : Fin 10 → K :=
  ![x 0, p.β₁*x 1, 3/p.δ₁*x 4, 4/p.γ*x 9, x 2, p.β₂*x 5,
    3/p.δ₂*x 8, x 7, p.β₃*x 6, x 3]

variable [CharZero K]

def change : (Fin 10 → K) ≃ₗ[K] (Fin 10 → K) where
  toFun := p.toSkew
  map_add' x y := by ext i; fin_cases i <;> simp [toSkew,mul_add]
  map_smul' a x := by ext i; fin_cases i <;> simp [toSkew,mul_left_comm]
  invFun y := ![y 0,y 1/p.β₁,y 4,y 9,y 2/(3/p.δ₁),y 5/p.β₂,
    y 8/p.β₃,y 7,y 6/(3/p.δ₂),y 3/(4/p.γ)]
  left_inv x := by
    ext i
    fin_cases i <;> simp [toSkew,p.hβ₁,p.hβ₂,p.hβ₃,p.hδ₁,p.hδ₂,p.hγ]
  right_inv x := by
    ext i
    fin_cases i <;> simp [toSkew,mul_div_cancel₀,p.hβ₁,p.hβ₂,p.hβ₃,p.hδ₁,p.hδ₂,p.hγ]

theorem change_apply (x : Fin 10 → K) : p.change x = p.toSkew x := rfl

theorem hhat_zero_ne {s : Fin 5 → K} (h : s 0 ≠ 0) : p.hhat s 0 ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero h p.hδ₁) p.hγ) (mul_ne_zero (by norm_num) p.hβ₁)

theorem hhat_one_ne {s : Fin 5 → K} (h : s 1 ≠ 0) : p.hhat s 1 ≠ 0 :=
  div_ne_zero (mul_ne_zero (neg_ne_zero.mpr h) p.hδ₂) (mul_ne_zero (by norm_num) p.hβ₂)

end Params
end
end Buchi.Xiao
