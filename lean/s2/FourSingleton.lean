import FourContacts

namespace Buchi.S2
open FourKind FourContacts

/-- In the asymmetric row, a contact whose parity agrees with that
    of the unique boundary sign must have degree zero. -/
theorem asymmetric_no_contact {h : FourContacts} {m : ℤ}
    (hn : ∀ a b c d, 0 ≤ h a b c d) (hp : PairSums h m)
    (A B C D : Bool)
    (hr : Restriction h m (m • parity asymmetric.signPoint A B C D) asymmetric.signPoint)
    (a b c d : Bool) (he : (a ^^ b ^^ c ^^ d) = (A ^^ B ^^ C ^^ D)) :
    h a b c d = 0 := by
  have hc := coefficient hp hr a b c d
  have hz : parity asymmetric.signPoint a b c d = parity asymmetric.signPoint A B C D := by
    unfold parity
    rw [he]
  rw [hz] at hc
  have hi (n : ℤ) (hu : n • parity asymmetric.signPoint A B C D = 0) : n = 0 := by
    apply sign_infinite
    unfold parity at hu
    split at hu
    · simpa only [zsmul_neg,neg_eq_zero] using hu
    · exact hu
  have hm := hi (m-(m-2*h a b c d-2*h (!a) (!b) (!c) (!d))) (by
    rw [sub_zsmul, ← hc,add_neg_cancel])
  have h₁ := hn a b c d
  have h₂ := hn (!a) (!b) (!c) (!d)
  omega

abbrev FiveContacts := Bool → Bool → Bool → Bool → Bool → ℤ

namespace FiveContacts

def omit₁ (h : FiveContacts) : FourContacts :=
  fun e d c a => h a false c d e + h a true c d e

def omit₃ (h : FiveContacts) : FourContacts :=
  fun a b c e => h a b c false e + h a b c true e

def Pair13 (h : FiveContacts) (m : ℤ) : Prop :=
  ∀ b d,
    h false b false d false + h false b false d true +
    h false b true d false + h false b true d true +
    h true b false d false + h true b false d true +
    h true b true d false + h true b true d true = m

private theorem parity_choice (A B C D E a c e : Bool) :
    (e ^^ D ^^ c ^^ a) = (E ^^ D ^^ C ^^ A) ∨
    (a ^^ (!B) ^^ c ^^ e) = (A ^^ B ^^ C ^^ E) := by
  have p (x y z w : Bool) : (x ^^ y ^^ z ^^ w) = ((w ^^ z ^^ x) ^^ y) := by
    cases x <;> cases y <;> cases z <;> cases w <;> decide
  have q (x y z w : Bool) : (x ^^ y ^^ z ^^ w) = ((x ^^ z ^^ w) ^^ y) := by
    cases x <;> cases y <;> cases z <;> cases w <;> decide
  rw [p e D c a,p E D C A,q a (!B) c e,q A B C E]
  cases (a ^^ c ^^ e) <;> cases (A ^^ C ^^ E) <;> cases B <;> cases D <;> decide

/-- With just one boundary sign, choose opposite pair product on indices
    one and three. Every extension agrees in parity with one of the two
    asymmetric projections, so all eight contacts vanish. -/
theorem singleton_exclude (A B C D E : Bool) (h : FiveContacts) (m : ℤ) (hm : 0 < m)
    (hn : ∀ a b c d e, 0 ≤ h a b c d e) (hp : h.Pair13 m)
    (hp₁ : PairSums h.omit₁ m) (hp₃ : PairSums h.omit₃ m)
    (hr₁ : Restriction h.omit₁ m (m • parity asymmetric.signPoint E D C A)
      asymmetric.signPoint)
    (hr₃ : Restriction h.omit₃ m (m • parity asymmetric.signPoint A B C E)
      asymmetric.signPoint) : False := by
  have hn₁ (e d c a : Bool) : 0 ≤ h.omit₁ e d c a :=
    add_nonneg (hn ..) (hn ..)
  have hn₃ (a b c e : Bool) : 0 ≤ h.omit₃ a b c e :=
    add_nonneg (hn ..) (hn ..)
  have hz (a c e : Bool) : h a (!B) c D e = 0 := by
    rcases parity_choice A B C D E a c e with h₁ | h₃
    · have he := asymmetric_no_contact hn₁ hp₁ E D C A hr₁ e D c a h₁
      unfold omit₁ at he
      have h₀ := hn a false c D e
      have h₁ := hn a true c D e
      cases (!B) <;> omega
    · have he := asymmetric_no_contact hn₃ hp₃ A B C E hr₃ a (!B) c e h₃
      unfold omit₃ at he
      have h₀ := hn a (!B) c false e
      have h₁ := hn a (!B) c true e
      cases D <;> omega
  have he := hp (!B) D
  simp only [hz,add_zero] at he
  exact hm.ne he

#print axioms singleton_exclude

end FiveContacts
end Buchi.S2
