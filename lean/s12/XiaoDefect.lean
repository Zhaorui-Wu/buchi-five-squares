import Mathlib

/-! The positive defect in (8.2), from four-bit atom products.
Each weight s below folds together the two possible values of the omitted
fifth bit. Pairing complementary words therefore gives a product of the
two corresponding t-coordinates. No coprimality is used. -/
namespace Buchi.Xiao.Defect

abbrev Word := Bool × Bool × Bool × Bool
abbrev Predicate := Word → Bool

def i (w : Word) := w.1
def j (w : Word) := w.2.1
def k (w : Word) := w.2.2.1
def l (w : Word) := w.2.2.2

variable {R : Type} [Field R] (s : Word → R)

def product (p : Predicate) : R := ∏ w, if p w then s w else 1
def pair (a b : Predicate) := product s fun w => a w && b w
def high := (product s fun w => (i w && j w && (k w || l w)) ||
    (k w && l w && (i w || j w))) * (product s fun w => i w && j w && k w && l w)
def whole := product s (fun _ => true)
def opposite (a b c d : Predicate) :=
  product s fun w => a w == b w && c w == d w && a w != c w
def ends := product s fun w => i w == j w && j w == k w && k w == l w

theorem pairs :
    pair s i j * pair s k l = high s * opposite s i j k l ∧
    pair s i k * pair s j l = high s * opposite s i k j l ∧
    pair s i l * pair s j k = high s * opposite s i l j k := by
  unfold pair high opposite product
  simp only [← Finset.prod_mul_distrib]
  refine ⟨?_,?_,?_⟩
  all_goals
    apply Finset.prod_congr rfl
    rintro ⟨a,b,c,d⟩ _
    cases a <;> cases b <;> cases c <;> cases d <;> simp [i,j,k,l]

theorem cycle :
    whole s * pair s i j * pair s j k * pair s k l * pair s i l * opposite s i k j l =
    product s i * product s j * product s k * product s l * ends s := by
  unfold whole pair opposite ends product
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  rintro ⟨a,b,c,d⟩ _
  cases a <;> cases b <;> cases c <;> cases d <;> simp [i,j,k,l]

#print axioms cycle

/-- The nonzero common ratio in the three pairings comes from words
with at least three set bits; the all-set word occurs twice. -/
theorem common {s : Word → R} (hs : ∀ w, s w ≠ 0) : high s ≠ 0 := by
  unfold high product
  apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;>
    intro w _ <;> split <;> simp [hs]

def gap (N a b : R) := (b-a)*(1 - N/(a*b))

theorem difference {a b c d : R} (N : R) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) :
    gap N b c * gap N a d * ((b-a)*(d-c)) -
      gap N a b * gap N c d * ((d-a)*(c-b)) =
    N * (b-a) * (c-b) * (d-c) * (d-a) * ((c-a)*(d-b)) / (a*b*c*d) := by
  unfold gap
  field_simp
  ring

def defect (N a b c d X Y : R) :=
  gap N b c * gap N a d * X - gap N a b * gap N c d * Y

variable {s : Word → R} {a b c d A B C D E F : R}

theorem pairing (h₀ : b-a = A * pair s i j) (h₁ : d-c = F * pair s k l) :
    high s * (A * F * opposite s i j k l) = (b-a)*(d-c) := by
  rw [h₀,h₁,mul_mul_mul_comm A _ F,(pairs s).1]
  ring

theorem defect_formula (hs : ∀ w, s w ≠ 0)
    (ha : a = product s i) (hb : b = product s j) (hc : c = product s k) (hd : d = product s l)
    (h₁ : b-a = A * pair s i j) (h₂ : c-a = B * pair s i k)
    (h₃ : d-a = C * pair s i l) (h₄ : c-b = D * pair s j k)
    (h₅ : d-b = E * pair s j l) (h₆ : d-c = F * pair s k l) :
    defect (whole s) a b c d (A*F*opposite s i j k l) (C*D*opposite s i l j k) =
      A*B*C*D*E*F * ends s := by
  have hn (p : Predicate) : product s p ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro w _
    split <;> simp [hs]
  have h₀ := difference (whole s) (ha.symm ▸ hn i : a ≠ 0) (hb.symm ▸ hn j : b ≠ 0)
    (hc.symm ▸ hn k : c ≠ 0) (hd.symm ▸ hn l : d ≠ 0)
  have hY : high s * (C * D * opposite s i l j k) = (d-a)*(c-b) := by
    rw [h₃,h₄,mul_mul_mul_comm C _ D,(pairs s).2.2]
    ring
  have hZ : (c-a)*(d-b) = high s * (B * E * opposite s i k j l) := by
    rw [h₂,h₅,mul_mul_mul_comm B _ E,(pairs s).2.1]
    ring
  apply mul_left_cancel₀ (common hs)
  unfold defect
  rw [mul_sub, mul_left_comm (high s) _ (A*F*_), mul_left_comm (high s) _ (C*D*_),
    pairing h₁ h₆,hY,h₀,hZ,h₁,h₄,h₆,h₃]
  rw [ha,hb,hc,hd]
  apply (div_eq_iff (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn i) (hn j)) (hn k)) (hn l))).mpr
  linear_combination high s * A * B * C * D * E * F * (cycle s)

#print axioms defect_formula

/-- The quartet 0123. The three opposite products are, respectively,
t3*t12, t5*t10 and t6*t9. The product endpoints is t0*t15. -/
theorem corrections {δ : R} (hδ : δ ≠ 0) (h₃₀ : (3 : R) ≠ 0)
    (hβ : B*E ≠ 0) (hs : ∀ w, s w ≠ 0)
    (ha : a = product s i) (hb : b = product s j) (hc : c = product s k) (hd : d = product s l)
    (h₁ : b-a = pair s i j) (h₂ : c-a = B * pair s i k)
    (h₃ : d-a = 3/δ * pair s i l) (h₄ : c-b = pair s j k)
    (h₅ : d-b = E * pair s j l) (h₆ : d-c = pair s k l)
    (hab : gap (whole s) a b = 1) (hbc : gap (whole s) b c = 1)
    (hcd : gap (whole s) c d = 1) (had : gap (whole s) a d = 3) :
    δ * opposite s i j k l - opposite s i l j k = B*E * ends s ∧
    δ * opposite s i k j l - 4/(B*E) * opposite s i l j k = ends s := by
  have hX : high s * opposite s i j k l = (b-a)*(d-c) := by
    rw [h₁,h₆,(pairs s).1]
  have hY : high s * (3/δ * opposite s i l j k) = (d-a)*(c-b) := by
    rw [h₃,h₄,mul_assoc (3/δ),(pairs s).2.2]; ring
  have hZ : high s * (B * E * opposite s i k j l) = (c-a)*(d-b) := by
    rw [h₂,h₅,mul_mul_mul_comm B _ E,(pairs s).2.1]; ring
  have hP : B*E * opposite s i k j l =
      opposite s i j k l + 3/δ * opposite s i l j k := by
    apply mul_left_cancel₀ (common hs)
    rw [hZ,mul_add,hX,hY]; ring
  have he := defect_formula (A:=1) (D:=1) (F:=1) hs ha hb hc hd
    (by rw [h₁,one_mul]) h₂ h₃ (by rw [h₄,one_mul]) h₅ (by rw [h₆,one_mul])
  rw [defect,hab,hbc,hcd,had] at he
  have he' : δ * opposite s i j k l - opposite s i l j k = B*E * ends s := by
    field_simp at he
    linear_combination he
  refine ⟨he',?_⟩
  field_simp at hP
  rw [div_mul_eq_mul_div,sub_div' hβ]
  apply (div_eq_iff hβ).mpr
  linear_combination hP + he'

#print axioms corrections

end Buchi.Xiao.Defect
