import XiaoDefect

/-! Reading the two missing terms in Xiao (v3), in the original numerical
labels. The bit of weight 16 is the omitted mark. -/
namespace Buchi.Xiao.Defect
variable {R : Type} [Field R]

def fold5 (a : Word → Bool → R) (w : Word) := a w false * a w true
def t (a : Word → Bool → R) (n : ℕ) :=
  a (n.testBit 0,n.testBit 1,n.testBit 2,n.testBit 3) false *
  a (!(n.testBit 0),!(n.testBit 1),!(n.testBit 2),!(n.testBit 3)) true

theorem unpack (a : Word → Bool → R) :
    opposite (fold5 a) i j k l = t a 3 * t a 12 ∧
    opposite (fold5 a) i k j l = t a 5 * t a 10 ∧
    opposite (fold5 a) i l j k = t a 6 * t a 9 ∧
    ends (fold5 a) = t a 0 * t a 15 := by
  simp [opposite, ends, product, Word, Fintype.prod_prod_type,
    i, j, k, l, fold5, t]
  simp (config := {ground := true})
  all_goals repeat' first | constructor | ac_rfl

variable {a : Word → Bool → R} {A B C D m β β' δ : R}

private theorem prod_ne (hs : ∀ w d, a w d ≠ 0) (p : Predicate) :
    product (fold5 a) p ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro w _
  split
  · exact mul_ne_zero (hs w false) (hs w true)
  · exact one_ne_zero

private theorem step {N I J : R} (ha : A ≠ 0) (hb : B ≠ 0)
    (h : A + N/A = m + I) (g : B + N/B = m + J) :
    gap N A B = J-I := by
  have h₁ : gap N A B = (B+N/B)-(A+N/A) := by
    unfold gap
    field_simp
    ring
  rw [h₁,h,g]
  ring

/-- Equality (8.2) with both missing right-hand sides restored. The
assumptions concern the original products, gaps and consecutive marks. -/
theorem numbered [CharZero R] (hs : ∀ w d, a w d ≠ 0) (hδ : δ ≠ 0) (hβ : β*β' ≠ 0)
    (ha : A = product (fold5 a) i) (hb : B = product (fold5 a) j)
    (hc : C = product (fold5 a) k) (hd : D = product (fold5 a) l)
    (h₁ : B-A = pair (fold5 a) i j) (h₂ : C-A = β * pair (fold5 a) i k)
    (h₃ : D-A = 3/δ * pair (fold5 a) i l) (h₄ : C-B = pair (fold5 a) j k)
    (h₅ : D-B = β' * pair (fold5 a) j l) (h₆ : D-C = pair (fold5 a) k l)
    (hA : A + whole (fold5 a)/A = m) (hB : B + whole (fold5 a)/B = m+1)
    (hC : C + whole (fold5 a)/C = m+2) (hD : D + whole (fold5 a)/D = m+3) :
    δ * (t a 3 * t a 12) - t a 6 * t a 9 = β*β' * (t a 0 * t a 15) ∧
    δ * (t a 5 * t a 10) - 4/(β*β') * (t a 6 * t a 9) = t a 0 * t a 15 := by
  have h0 : A + whole (fold5 a)/A = m + 0 := by rw [add_zero,hA]
  have na : A ≠ 0 := ha.symm ▸ prod_ne hs i
  have nb : B ≠ 0 := hb.symm ▸ prod_ne hs j
  have nc : C ≠ 0 := hc.symm ▸ prod_ne hs k
  have nd : D ≠ 0 := hd.symm ▸ prod_ne hs l
  obtain ⟨hX, hZ, hY, hT⟩ := unpack a
  rw [← hX, ← hZ, ← hY, ← hT]
  exact corrections hδ (by norm_num) hβ (fun w => mul_ne_zero (hs w false) (hs w true))
    ha hb hc hd h₁ h₂ h₃ h₄ h₅ h₆
    (by rw [step na nb h0 hB]; ring) (by rw [step nb nc hB hC]; ring)
    (by rw [step nc nd hC hD]; ring) (by rw [step na nd h0 hD]; ring)

#print axioms numbered

/-- Neither discarded term can vanish on positive rational data. -/
theorem positive_terms (s : Word → Bool → ℚ) (hs : ∀ w d, 0 < s w d)
    {u v : ℚ} (hu : 0 < u) (hv : 0 < v) :
    0 < u*v * (t s 0 * t s 15) ∧ 0 < t s 0 * t s 15 := by
  have ht (n : ℕ) : 0 < t s n := mul_pos (hs _ _) (hs _ _)
  exact ⟨mul_pos (mul_pos hu hv) (mul_pos (ht 0) (ht 15)), mul_pos (ht 0) (ht 15)⟩

#print axioms positive_terms

end Buchi.Xiao.Defect
