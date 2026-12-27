import BranchGenus
open AlgebraicFunctionFields.V Module IntermediateField
open scoped WithZero
noncomputable section
namespace Buchi.S4

variable {k F E : Type} [Field k] 
  [Field F] [Algebra k F]
  [Field E] [Algebra k E]

/-- A marked split Weierstrass presentation. -/
structure Mark (k F : Type) [Field k] [Field F] [Algebra k F] where
  q : valuationSubringInProof k F
  x : F
  y : F
  a : k
  b : k
  ha : a ≠ 0
  hb : b ≠ 0
  hab : a ≠ b
  cubic : y ^ 2 = x * (x - algebraMap k F a) * (x - algebraMap k F b)
  pole : q.valuationIdentity x = -2
  regular : ∀ P : valuationSubringInProof k F, P ≠ q → 0 ≤ P.valuationIdentity x

theorem shiftUnit (P : valuationSubringInProof k F) {x : F}
    (hp : 0 < P.valuationIdentity x) {a : k} (ha : a ≠ 0) :
    P.valuationIdentity (x - algebraMap k F a) = 0 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp [valuationSubringInProof.valuationIdentity] at hp
  have h := (P.valuationIdentityPos hx).mp hp
  have h' : P.1 x < P.1 (algebraMap k F a) := by rwa [P.2.2 a ha]
  refine Eq.trans ?_ (P.algebraMapEqZero a)
  simp only [valuationSubringInProof.valuationIdentity, P.1.map_sub_eq_of_lt_right h']

/-- Distinct factors give even orders at zeros; at a pole all three
orders coincide, and 3 is odd. -/
theorem cubicEven (P : valuationSubringInProof k F) {x y : F}
    {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) (hy : y ≠ 0)
    (hc : y ^ 2 = x * (x - algebraMap k F a) * (x - algebraMap k F b)) :
    P.valuationIdentity x % 2 = 0 := by
  have hn := pow_ne_zero 2 hy
  rw [hc, mul_ne_zero_iff, mul_ne_zero_iff] at hn
  have hv := congrArg P.valuationIdentity hc
  rw [pow_two, P.orderIdentity_2 hy hy, P.orderIdentity_2 (mul_ne_zero hn.1.1 hn.1.2) hn.2,
    P.orderIdentity_2 hn.1.1 hn.1.2] at hv
  rcases lt_trichotomy (P.valuationIdentity x) 0 with h|h|h
  · rw [shiftPole P h, shiftPole P h] at hv
    omega
  · omega
  · rw [shiftUnit P h ha, shiftUnit P h hb] at hv
    omega

namespace Mark
variable (M : Mark k F)

theorem x_ne : M.x ≠ 0 := by
  have h := M.pole
  rintro he
  simp [he, valuationSubringInProof.valuationIdentity] at h

theorem shift_ne (c : k) : M.x - algebraMap k F c ≠ 0 := by
  have h := M.pole
  intro he
  rw [sub_eq_zero.mp he, M.q.algebraMapEqZero] at h
  omega

theorem y_ne : M.y ≠ 0 := by
  have h : M.y ^ 2 ≠ 0 := by
    rw [M.cubic]
    exact mul_ne_zero (mul_ne_zero M.x_ne (M.shift_ne _)) (M.shift_ne _)
  exact fun e => h (by simp [e])

theorem evenX (P : valuationSubringInProof k F) :
    P.valuationIdentity M.x % 2 = 0 := cubicEven P M.ha M.hb M.y_ne M.cubic

theorem evenShift (P : valuationSubringInProof k F) :
    P.valuationIdentity (M.x - algebraMap k F M.a) % 2 = 0 := by
  apply cubicEven P (neg_ne_zero.mpr M.ha) (sub_ne_zero.mpr M.hab.symm) M.y_ne
  rw [M.cubic, map_neg, map_sub]
  ring

def first : F := algebraMap k F M.a * M.x

theorem valFirst (P : valuationSubringInProof k F) :
    P.valuationIdentity M.first = P.valuationIdentity M.x := by
  rw [first, P.orderIdentity_2 ((map_ne_zero _).mpr M.ha) M.x_ne, P.algebraMapEqZero, zero_add]

theorem first_ne : M.first ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr M.ha) M.x_ne

end Mark

#print axioms Mark.evenShift
end Buchi.S4
