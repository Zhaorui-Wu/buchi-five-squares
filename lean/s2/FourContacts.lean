import FourTraceBridge

namespace Buchi.S2

/-- Contact degrees indexed by the four signs. -/
abbrev FourContacts := Bool → Bool → Bool → Bool → ℤ

namespace FourContacts

/-- For each pair of prescribed signs, sum over the four extensions.
    The two free signs can start either way round. -/
def PairSums (h : FourContacts) (m : ℤ) : Prop :=
  ∀ a b c d,
    h a b c d + h a b c (!d) + h a b (!c) d + h a b (!c) (!d) = m ∧
    h a b c d + h a b c (!d) + h a (!b) c d + h a (!b) c (!d) = m ∧
    h a b c d + h a b (!c) d + h a (!b) c d + h a (!b) (!c) d = m ∧
    h a b c d + h a b c (!d) + h (!a) b c d + h (!a) b c (!d) = m ∧
    h a b c d + h a b (!c) d + h (!a) b c d + h (!a) b (!c) d = m ∧
    h a b c d + h a (!b) c d + h (!a) b c d + h (!a) (!b) c d = m

def flips (h : FourContacts) (a b c d : Bool) : ℤ :=
  h (!a) b c d + h a (!b) c d + h a b (!c) d + h a b c (!d)

/-- Two copies of the six matching pair sums plus the six opposite
    pair sums, less three times the total, kill all terms at distances
    two and three. This proves (2) directly from (1). -/
theorem neighbors {h : FourContacts} {m : ℤ} (hp : PairSums h m) (a b c d : Bool) :
    3*h a b c d + flips h a b c d + h (!a) (!b) (!c) (!d) = 2*m := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := hp a b c d
  have h' := hp (!a) (!b) (!c) (!d)
  simp only [Bool.not_not] at h'
  obtain ⟨f₁,f₂,f₃,f₄,f₅,f₆⟩ := h'
  have g₁ := (hp a (!b) c d).1
  have g₂ := (hp (!a) b c d).1
  unfold flips
  apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
  linear_combination 2*(e₁+e₂+e₃+e₄+e₅+e₆) + f₁+f₂+f₃+f₄+f₅+f₆ -
    3*(e₁+g₁+g₂+f₁)

variable {G : Type} [AddCommGroup G]

def parity (T : G) (a b c d : Bool) : G :=
  if a ^^ b ^^ c ^^ d then -T else T

/-- Plane restriction (3) after pushforward. Each of the five neighboring
    signs appears separately. The hyperplane has two pairs of opposite
    signs, hence zero group sum. -/
def Restriction (h : FourContacts) (m : ℤ) (D T : G) : Prop :=
  ∀ a b c d, D + (h (!a) b c d • parity T (!a) b c d +
    h a (!b) c d • parity T a (!b) c d +
    h a b (!c) d • parity T a b (!c) d +
    h a b c (!d) • parity T a b c (!d) +
    h (!a) (!b) (!c) (!d) • parity T (!a) (!b) (!c) (!d)) =
    (m-h a b c d) • (-parity T a b c d)

theorem coefficient {h : FourContacts} {m : ℤ} {D T : G} (hp : PairSums h m)
    (hr : Restriction h m D T) (a b c d : Bool) :
    D = (m-2*h a b c d-2*h (!a) (!b) (!c) (!d)) • parity T a b c d := by
  have he := hr a b c d
  have hne := neighbors hp a b c d
  unfold flips at hne
  have hf : parity T (!a) b c d = -parity T a b c d ∧
      parity T a (!b) c d = -parity T a b c d ∧
      parity T a b (!c) d = -parity T a b c d ∧
      parity T a b c (!d) = -parity T a b c d ∧
      parity T (!a) (!b) (!c) (!d) = parity T a b c d := by
    cases a <;> cases b <;> cases c <;> cases d <;> simp [parity]
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hf
  rw [h₁,h₂,h₃,h₄,h₅] at he
  simp only [zsmul_neg, ← neg_zsmul, ← add_zsmul] at he
  rw [eq_sub_of_add_eq he, sub_eq_add_neg, ← neg_zsmul, ← add_zsmul]
  congr 1
  omega

def Rule (m : ℤ) (D T : G) : Prop :=
  ∃ h : FourContacts, (∀ a b c d, 0 ≤ h a b c d) ∧ PairSums h m ∧ Restriction h m D T

/-- The two opposite parities furnish both bounds whenever T has
    infinite order; no bound is imposed on torsion sign points. -/
theorem Rule.multiple {m : ℤ} {D T : G} (hr : Rule m D T) :
    ∃ n : ℤ, D = n • T ∧ ((∀ j : ℤ, j • T = 0 → j = 0) → |n| ≤ m) := by
  obtain ⟨h,hn,hp,he⟩ := hr
  have h₁ := coefficient hp he false false false false
  have h₂ := coefficient hp he false false false true
  simp only [parity, Bool.not_false, Bool.not_true, Bool.false_xor,
    Bool.false_eq_true, ite_false, ite_true, zsmul_neg, ← neg_zsmul] at h₁ h₂
  refine ⟨_,h₁,?_⟩
  intro ht
  have hz := ht ((m-2*h false false false false-2*h true true true true) -
    -(m-2*h false false false true-2*h true true true false)) (by
      rw [sub_zsmul,← h₁,← h₂,add_neg_cancel])
  have ha := hn false false false false
  have hb := hn true true true true
  have hc := hn false false false true
  have hd := hn true true true false
  rw [abs_le]
  omega

#print axioms Rule.multiple

end FourContacts
end Buchi.S2
