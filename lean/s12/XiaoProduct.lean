import XiaoDefect

/-! Quartet weights, with the fifth bit already folded into s as in XiaoDefect.
The common factor can be read off word by word without extracting fourth roots. -/

namespace Buchi.Xiao.Defect
variable {R : Type} [Field R] (s : Word → R)

/-- A singleton of the quartet or the complementary triple: after unfolding
the omitted bit o this is the product of the two t-factors indexed by {a}
and {a,o}. -/
def solo (a b c d : Predicate) : R :=
  product s fun w => (a w != b w) && (b w == c w) && (c w == d w)

/-- For each vertex the surplus multiplicity over its own mark is exactly
one on triples and two on the full quartet.  Hence the common factor is
the same one already used in the three opposite-pair products. -/
theorem quartet_product :
    solo s i j k l * pair s i j * pair s i k * pair s i l = product s i * high s ∧
    solo s j i k l * pair s i j * pair s j k * pair s j l = product s j * high s ∧
    solo s k i j l * pair s i k * pair s j k * pair s k l = product s k * high s ∧
    solo s l i j k * pair s i l * pair s j l * pair s k l = product s l * high s := by
  unfold solo pair high product
  simp only [← Finset.prod_mul_distrib]
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    apply Finset.prod_congr rfl
    rintro ⟨a,b,c,d⟩ _
    cases a <;> cases b <;> cases c <;> cases d <;> simp [i,j,k,l,mul_assoc]

private theorem divide_triple {P V W Z x H A B C u v w : R}
    (he : P * V * W * Z = x * H)
    (hu : u = A * V) (hv : v = B * W) (hw : w = C * Z)
    (hn : u ≠ 0) (hm : v ≠ 0) (hp : w ≠ 0) :
    P / (A*B*C) = H * (x / (u*v*w)) := by
  have hA : A ≠ 0 := fun hz => hn (by rw [hu,hz,zero_mul])
  have hB : B ≠ 0 := fun hz => hm (by rw [hv,hz,zero_mul])
  have hC : C ≠ 0 := fun hz => hp (by rw [hw,hz,zero_mul])
  rw [← mul_div_assoc]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hA hB) hC)
    (mul_ne_zero (mul_ne_zero hn hm) hp)).mpr
  rw [hu,hv,hw]
  linear_combination A * B * C * he

variable {s : Word → R} {a b c d A B C D E F : R}

/-- The signed weights are proportional to x divided by the signed
Vandermonde denominator. Only nonvanishing, not positivity, is needed. -/
theorem quartet_ratio (hs : ∀ w, s w ≠ 0)
    (ha : a = product s i) (hb : b = product s j) (hc : c = product s k) (hd : d = product s l)
    (h₁ : b-a = A * pair s i j) (h₂ : c-a = B * pair s i k)
    (h₃ : d-a = C * pair s i l) (h₄ : c-b = D * pair s j k)
    (h₅ : d-b = E * pair s j l) (h₆ : d-c = F * pair s k l)
    (h₁' : b-a ≠ 0) (h₂' : c-a ≠ 0) (h₃' : d-a ≠ 0)
    (h₄' : c-b ≠ 0) (h₅' : d-b ≠ 0) (h₆' : d-c ≠ 0) :
    ∃ t : R, t ≠ 0 ∧
      solo s i j k l / (A*B*C) = t * (a/((a-b)*(a-c)*(a-d))) ∧
      -(solo s j i k l / (A*D*E)) = t * (b/((b-a)*(b-c)*(b-d))) ∧
      solo s k i j l / (B*D*F) = t * (c/((c-a)*(c-b)*(c-d))) ∧
      -(solo s l i j k / (C*E*F)) = t * (d/((d-a)*(d-b)*(d-c))) := by
  obtain ⟨ei,ej,ek,el⟩ := quartet_product s
  rw [← ha] at ei
  rw [← hb] at ej
  rw [← hc] at ek
  rw [← hd] at el
  refine ⟨-high s,neg_ne_zero.mpr (common hs),?_,?_,?_,?_⟩
  · rw [← neg_sub b a, ← neg_sub c a, ← neg_sub d a]
    simp only [neg_mul,mul_neg,neg_neg,div_neg_eq_neg_div]
    exact divide_triple ei h₁ h₂ h₃ h₁' h₂' h₃'
  · rw [← neg_sub c b, ← neg_sub d b]
    simp only [neg_mul,mul_neg,neg_neg,neg_inj]
    exact divide_triple ej h₁ h₄ h₅ h₁' h₄' h₅'
  · rw [← neg_sub d c]
    simp only [neg_mul,mul_neg,neg_neg,div_neg_eq_neg_div]
    exact divide_triple ek h₂ h₄ h₆ h₂' h₄' h₆'
  · rw [neg_mul,neg_inj]
    exact divide_triple el h₃ h₅ h₆ h₃' h₅' h₆'

#print axioms quartet_ratio
end Buchi.Xiao.Defect
