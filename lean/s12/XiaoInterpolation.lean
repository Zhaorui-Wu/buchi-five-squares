import XiaoMatrix
import XiaoProduct

/-! Four-point interpolation and the two corrected rows for the omitted mark 1.
The divided-difference arguments work over an arbitrary field. -/
namespace Buchi.Xiao
variable {R : Type} [Field R] {a b c d : R}

private theorem quadratic_sum (u v w : R)
    (h₁ : b-a ≠ 0) (h₂ : c-a ≠ 0) (h₃ : d-a ≠ 0)
    (h₄ : c-b ≠ 0) (h₅ : d-b ≠ 0) (h₆ : d-c ≠ 0) :
    (u*a^2+v*a+w) / ((a-b)*(a-c)*(a-d)) +
    (u*b^2+v*b+w) / ((b-a)*(b-c)*(b-d)) +
    (u*c^2+v*c+w) / ((c-a)*(c-b)*(c-d)) +
    (u*d^2+v*d+w) / ((d-a)*(d-b)*(d-c)) = 0 := by
  rw [← neg_sub b a, ← neg_sub c a, ← neg_sub d a,
    ← neg_sub c b, ← neg_sub d b, ← neg_sub d c]
  field_simp
  ring

/-- Given the signed ratios on the quartet of nodes a,b,c,d with respective
marks i,j,k,r, their zeroth and first moments both vanish. -/
theorem quartet_interpolation {i j k r m N A B C D : R}
    (h₁ : b-a ≠ 0) (h₂ : c-a ≠ 0) (h₃ : d-a ≠ 0)
    (h₄ : c-b ≠ 0) (h₅ : d-b ≠ 0) (h₆ : d-c ≠ 0)
    (ha : i*a = a^2 - m*a + N) (hb : j*b = b^2 - m*b + N)
    (hc : k*c = c^2 - m*c + N) (hd : r*d = d^2 - m*d + N)
    (ht : ∃ t : R, t ≠ 0 ∧
      A = t * (a / ((a-b)*(a-c)*(a-d))) ∧
      -B = t * (b / ((b-a)*(b-c)*(b-d))) ∧
      C = t * (c / ((c-a)*(c-b)*(c-d))) ∧
      -D = t * (d / ((d-a)*(d-b)*(d-c)))) :
    A-B+C-D = 0 ∧ i*A-j*B+k*C-r*D = 0 := by
  obtain ⟨t,_,e₁,e₂,e₃,e₄⟩ := ht
  constructor
  · have h := quadratic_sum 0 1 0 h₁ h₂ h₃ h₄ h₅ h₆
    simp only [zero_mul,zero_add,one_mul,add_zero] at h
    rw [sub_eq_add_neg, sub_eq_add_neg, e₁,e₂,e₃,e₄, ← mul_add, ← mul_add, ← mul_add,
      h,mul_zero]
  · have h := quadratic_sum 1 (-m) N h₁ h₂ h₃ h₄ h₅ h₆
    simp only [one_mul,neg_mul,← sub_eq_add_neg,← ha,← hb,← hc,← hd] at h
    rw [sub_eq_add_neg, sub_eq_add_neg, ← mul_neg, ← mul_neg, e₁,e₂,e₃,e₄,
      mul_left_comm i t, mul_left_comm j t, mul_left_comm k t, mul_left_comm r t,
      ← mul_div_assoc i, ← mul_div_assoc j, ← mul_div_assoc k, ← mul_div_assoc r,
      ← mul_add, ← mul_add, ← mul_add, h,mul_zero]

namespace Params
variable [CharZero R] (p : Params R) {P₀ P₂ P₃ P₄ : R}

/-- The two rows obtained on 0,2,3,4 by eliminating the last, respectively
first, column of the moment system. -/
theorem omitted_one_rows
    (h₀ : P₀ / (p.β₁*(3/p.δ₁)*(4/p.γ)) - P₂ / (p.β₁*1*p.β₃) +
      P₃ / (3/p.δ₁*1*1) - P₄ / (4/p.γ*p.β₃*1) = 0)
    (h₁ : 0 * (P₀ / (p.β₁*(3/p.δ₁)*(4/p.γ))) - 2 * (P₂ / (p.β₁*1*p.β₃)) +
      3 * (P₃ / (3/p.δ₁*1*1)) - 4 * (P₄ / (4/p.γ*p.β₃*1)) = 0) :
    p.γ * P₀ = -p.β₁ * P₃ + 6 / (p.δ₁*p.β₃) * P₂ ∧
      p.γ * P₄ = p.β₃ * p.δ₁ * P₃ - 2 / p.β₁ * P₂ := by
  constructor
  · linear_combination (norm := (field_simp [p.hβ₁,p.hβ₃,p.hγ,p.hδ₁]; ring))
      (3*p.β₁/p.δ₁) * (4*h₀-h₁)
  · linear_combination (norm := (field_simp [p.hβ₁,p.hβ₃,p.hγ,p.hδ₁]; ring)) -p.β₃ * h₁

/-- Swapping the two betas cannot preserve both equations when the
singleton product P₂ is nonzero and the betas are unequal. -/
theorem swapped_rows_incompatible (hne : p.β₁ ≠ p.β₃) (hP : P₂ ≠ 0)
    (hc : p.γ * P₀ = -p.β₁ * P₃ + 6 / (p.δ₁*p.β₃) * P₂ ∧
      p.γ * P₄ = p.β₃ * p.δ₁ * P₃ - 2 / p.β₁ * P₂) :
    ¬ (p.γ * P₀ = -p.β₃ * P₃ + 6 / (p.δ₁*p.β₁) * P₂ ∧
      p.γ * P₄ = p.β₁ * p.δ₁ * P₃ - 2 / p.β₃ * P₂) := by
  rintro ⟨hs₇,hs₈⟩
  have he : 4*(p.β₁-p.β₃)*P₂ = 0 := by
    linear_combination (norm := (field_simp [p.hβ₁,p.hβ₃,p.hδ₁]; ring))
      p.β₁*p.β₃*((hc.2-hs₈)-p.δ₁*(hc.1-hs₇))
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)) hP) he

end Params

namespace Defect
variable {s : Word → R} {m N : R}

private theorem nonzero_product (hs : ∀ w, s w ≠ 0) (u : Predicate) :
    product s u ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro w _
  split <;> simp [hs]

private theorem mark_id {I : R} {u : Predicate} (hs : ∀ w, s w ≠ 0)
    (ha : a = product s u) (h : a+N/a = m+I) :
    I*a = a^2 - m*a + N := by
  have hn : a ≠ 0 := ha.symm ▸ nonzero_product hs u
  have e := congrArg (fun t => t*a) h
  rw [add_mul,div_mul_cancel₀ _ hn] at e
  linear_combination -e

/-- Zeroth and first moments for any four marks; N may in particular be
the product of all folded atoms. -/
theorem quartet_moments {I J K L A B C D E F : R} (hs : ∀ w, s w ≠ 0)
    (ha : a = product s i) (hb : b = product s j) (hc : c = product s k) (hd : d = product s l)
    (h₁ : b-a = A * pair s i j) (h₂ : c-a = B * pair s i k)
    (h₃ : d-a = C * pair s i l) (h₄ : c-b = D * pair s j k)
    (h₅ : d-b = E * pair s j l) (h₆ : d-c = F * pair s k l)
    (h₁' : b-a ≠ 0) (h₂' : c-a ≠ 0) (h₃' : d-a ≠ 0)
    (h₄' : c-b ≠ 0) (h₅' : d-b ≠ 0) (h₆' : d-c ≠ 0)
    (hI : a+N/a = m+I) (hJ : b+N/b = m+J) (hK : c+N/c = m+K) (hL : d+N/d = m+L) :
    solo s i j k l / (A*B*C) - solo s j i k l / (A*D*E) +
      solo s k i j l / (B*D*F) - solo s l i j k / (C*E*F) = 0 ∧
    I * (solo s i j k l / (A*B*C)) - J * (solo s j i k l / (A*D*E)) +
      K * (solo s k i j l / (B*D*F)) - L * (solo s l i j k / (C*E*F)) = 0 :=
  quartet_interpolation h₁' h₂' h₃' h₄' h₅' h₆' (mark_id hs ha hI) (mark_id hs hb hJ)
    (mark_id hs hc hK) (mark_id hs hd hL)
    (quartet_ratio hs ha hb hc hd h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆')

/-- From the quartet atoms and the original mark equations, the corrected
rows follow and the printed pair cannot follow for unequal betas. -/
theorem omitted_one [CharZero R] (p : Params R) (hs : ∀ w, s w ≠ 0)
    (ha : a = product s i) (hb : b = product s j) (hc : c = product s k) (hd : d = product s l)
    (h₁ : b-a = p.β₁ * pair s i j) (h₂ : c-a = 3/p.δ₁ * pair s i k)
    (h₃ : d-a = 4/p.γ * pair s i l) (h₄ : c-b = pair s j k)
    (h₅ : d-b = p.β₃ * pair s j l) (h₆ : d-c = pair s k l)
    (hI : a+N/a = m) (hJ : b+N/b = m+2) (hK : c+N/c = m+3) (hL : d+N/d = m+4) :
    (p.γ * solo s i j k l = -p.β₁ * solo s k i j l + 6 / (p.δ₁*p.β₃) * solo s j i k l ∧
      p.γ * solo s l i j k = p.β₃ * p.δ₁ * solo s k i j l - 2 / p.β₁ * solo s j i k l) ∧
    (p.β₁ ≠ p.β₃ → ¬ (p.γ * solo s i j k l = -p.β₃ * solo s k i j l + 6 / (p.δ₁*p.β₁) * solo s j i k l ∧
      p.γ * solo s l i j k = p.β₁ * p.δ₁ * solo s k i j l - 2 / p.β₃ * solo s j i k l)) := by
  have hn (u v : Predicate) : pair s u v ≠ 0 := nonzero_product hs _
  have moments := quartet_moments (D:=1) (F:=1) hs ha hb hc hd h₁ h₂ h₃
    (by rw [h₄,one_mul]) h₅ (by rw [h₆,one_mul])
    (by rw [h₁]; exact mul_ne_zero p.hβ₁ (hn i j))
    (by rw [h₂]; exact mul_ne_zero (div_ne_zero (by norm_num) p.hδ₁) (hn i k))
    (by rw [h₃]; exact mul_ne_zero (div_ne_zero (by norm_num) p.hγ) (hn i l))
    (by rw [h₄]; exact hn j k) (by rw [h₅]; exact mul_ne_zero p.hβ₃ (hn j l))
    (by rw [h₆]; exact hn k l) (I:=0) (by rw [add_zero,hI]) hJ hK hL
  have rows := p.omitted_one_rows moments.1 moments.2
  exact ⟨rows, fun ne => p.swapped_rows_incompatible ne (nonzero_product hs _) rows⟩

#print axioms quartet_moments
#print axioms omitted_one
end Defect
end Buchi.Xiao

