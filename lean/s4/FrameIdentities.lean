import FrameCubic
namespace Buchi.S4
noncomputable section

theorem vieta_eval {k F : Type} [Field k] [Field F] (φ : k →+* F)
    {a b c d r s t : k} {x z : F}
    (h₁ : r+s+t = -b) (h₂ : r*s+r*t+s*t = a*c) (h₃ : r*s*t = -(a^2*d))
    (h : z^2 = φ a*x^3 + φ b*x^2 + φ c*x + φ d) :
    (φ a*z)^2 = (φ a*x-φ r)*(φ a*x-φ s)*(φ a*x-φ t) := by
  have e₁ := congrArg φ h₁
  have e₂ := congrArg φ h₂
  have e₃ := congrArg φ h₃
  simp only [map_mul,map_pow,map_neg,map_add] at e₁ e₂ e₃
  rw [mul_pow,h]
  linear_combination ((φ a*x)^2)*e₁ - (φ a*x)*e₂ + e₃

theorem vieta_zero {k : Type} [Field k] {a b c d r s t : k}
    (h₁ : r+s+t = -b) (h₂ : r*s+r*t+s*t = a*c) (h₃ : r*s*t = -(a^2*d)) :
    ∀ w ∈ ({r,s,t} : Set k), w^3+b*w^2+a*c*w+a^2*d = 0 := by
  intro w hw
  have hz : (w-r)*(w-s)*(w-t) = 0 := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl <;> simp
  linear_combination hz + (w^2)*h₁ - w*h₂ + h₃

#print axioms vieta_eval
#print axioms vieta_zero
end
end Buchi.S4
