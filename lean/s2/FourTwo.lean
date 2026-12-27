import FourIntegral
import FourClass
import FourResidues

namespace Buchi.S2

/-- In a primitive progression of five integers, two rational square
    classes cannot both occur twice unless they are the same class.
    The values may be negative and no primitivity of their roots is assumed. -/
theorem four_two_classes (A B : ℤ) (h : IsCoprime A B) (f : Fin 5 → Bool)
    (h₁ : ∃ i j, i ≠ j ∧ f i = true ∧ f j = true)
    (h₂ : ∃ i j, i ≠ j ∧ f i = false ∧ f j = false)
    (hs : ∀ i j, f i = f j → ∃ q : ℚ,
      (A:ℚ) + i.val*B = (A + (j.val:ℚ)*B)*q^2) :
    ∃ b : ℤ, Squarefree b ∧ ∀ i : Fin 5, ∃ z : ℤ, A + (i.val:ℤ)*B = b*z^2 := by
  obtain ⟨i,j,hij,hi,hj⟩ := h₁
  obtain ⟨k,l,hkl,hk,hl⟩ := h₂
  obtain ⟨b,hb,hb'⟩ := four_class_integral (A+i.val*B)
  obtain ⟨c,_,hc'⟩ := four_class_integral (A+k.val*B)
  let d (s : Fin 5) := if f s then b else c
  have ht (s : Fin 5) : ∃ z : ℤ, A + (s.val:ℤ)*B = d s * z^2 := by
    unfold d
    split
    · next hf =>
      apply hb'
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hs s i (hf.trans hi.symm)
    · next hf =>
      apply hc'
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using
        hs s k (by simp [hf,hk])
  choose z he using ht
  have hdiv := four_index_dvd A B d z h he
  have db := four_repeat_bound d b hdiv ⟨i,j,hij,by simp [d,hi],by simp [d,hj]⟩
  have dc := four_repeat_bound d c hdiv ⟨k,l,hkl,by simp [d,hk],by simp [d,hl]⟩
  have hbc : b = c := four_residues A B b c d z (four_odd A B h) he
    (by intro s; unfold d; split <;> simp) ⟨i,by simp [d,hi]⟩ ⟨k,by simp [d,hk]⟩ db dc hdiv
  exact ⟨b,hb,fun s => ⟨z s,by simpa [d,← hbc] using he s⟩⟩

/-- If the two marked classes really differ then the second class
    has only one exceptional index, after a possible change of labels. -/
theorem four_two_excluded (A B : ℤ) (h : IsCoprime A B) (f : Fin 5 → Bool)
    (h₁ : ∃ i j, i ≠ j ∧ f i = true ∧ f j = true)
    (h₂ : ∃ i j, i ≠ j ∧ f i = false ∧ f j = false)
    (hs : ∀ i j, f i = f j → ∃ q : ℚ,
      (A:ℚ) + i.val*B = (A + (j.val:ℚ)*B)*q^2)
    (i j : Fin 5) (hj : A + (j.val:ℤ)*B ≠ 0)
    (hd : ¬ ∃ q : ℚ, (A:ℚ) + i.val*B = (A + (j.val:ℚ)*B)*q^2) : False := by
  obtain ⟨b,_,he⟩ := four_two_classes A B h f h₁ h₂ hs
  obtain ⟨x,hx⟩ := he i
  obtain ⟨y,hy⟩ := he j
  have hn : y ≠ 0 := fun h0 => hj (by simp [hy,h0])
  apply hd
  refine ⟨(x:ℚ)/y, ?_⟩
  have hx' := congrArg (Int.cast (R := ℚ)) hx
  have hy' := congrArg (Int.cast (R := ℚ)) hy
  push_cast at hx' hy'
  rw [hx',hy']
  field_simp

#print axioms four_two_excluded
end Buchi.S2
