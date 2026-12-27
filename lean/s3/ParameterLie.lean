import Mathlib

/-! The infinitesimal product rule on binary forms, in monomial coordinates.
Write A i r for the coefficient of e_(i+r) in A(e_i), padded with zeros.
The coefficient of f_(i+j+r) in B(f_(i+j)) is A i r + A j r. -/

namespace Buchi.S3
noncomputable section

variable {k : Type*} [Field k] [CharZero k] {a : ℕ}

/-- Each diagonal is affine in the column index. -/
private theorem lie_affine (F : ℕ → k)
    (h : ∀ i, i < a → F (i+1) + F 0 = F i + F 1) :
    ∀ i ≤ a, F i = F 0 + (i:k) * (F 1 - F 0) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have he := h i hi
    rw [ih (by omega)] at he
    push_cast
    linear_combination he

/-- Trace zero determines the constant term of the middle diagonal. -/
private theorem lie_center (F : ℕ → k)
    (h : ∀ i ≤ a, F i = F 0 + (i:k) * (F 1 - F 0))
    (ht : ∑ i ∈ Finset.range (a+1), F i = 0) :
    2 * F 0 + (a:k) * (F 1 - F 0) = 0 := by
  have hs : (∑ i ∈ Finset.range (a+1), (i:k)) * 2 = ((a:k)+1) * a := by
    rw [← Nat.cast_sum]
    have hh := Finset.sum_range_id_mul_two (a+1)
    rw [Nat.add_sub_cancel] at hh
    exact_mod_cast hh
  have he : ((a:k)+1) * F 0 + (∑ i ∈ Finset.range (a+1), (i:k)) * (F 1 - F 0) = 0 := by
    have hf : (∑ i ∈ Finset.range (a+1), F i) =
        ∑ i ∈ Finset.range (a+1), (F 0 + (i:k) * (F 1 - F 0)) :=
      Finset.sum_congr rfl (fun i hi => h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    rw [hf,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,← Finset.sum_mul] at ht
    simpa only [Nat.cast_add,Nat.cast_one] using ht
  have hn : (a:k)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero a)
  apply (mul_eq_zero.mp (show ((a:k)+1) * (2*F 0 + (a:k)*(F 1 - F 0)) = 0 from ?_)).resolve_left hn
  linear_combination 2*he - (F 1 - F 0)*hs

/-- Traceless operators compatible with multiplication of degree-a forms
are the infinitesimal lowering, diagonal, and raising operators. -/
theorem parameterLie_diagonals (A : ℕ → ℤ → k)
    (hout : ∀ i ≤ a, ∀ r, (i:ℤ)+r < 0 ∨ (a:ℤ) < (i:ℤ)+r → A i r = 0)
    (hprod : ∀ i, i < a → ∀ r, A (i+1) r + A 0 r = A i r + A 1 r)
    (htr : ∑ i ∈ Finset.range (a+1), A i 0 = 0) :
    ∃ b c d : k, ∀ i ≤ a, ∀ r : ℤ, A i r =
      if r = -1 then (i:k)*b else
      if r = 0 then ((i:k)-(a:k)/2)*c else
      if r = 1 then ((a:k)-(i:k))*d else 0 := by
  have hlin (r : ℤ) := lie_affine (a := a) (fun i => A i r) (fun i hi => hprod i hi r)
  have hmid := lie_center (fun i => A i 0) (hlin 0) htr
  refine ⟨A 1 (-1), A 1 0 - A 0 0, A 0 1 - A 1 1, ?_⟩
  intro i hi r
  have he : A i r = A 0 r + (i:k)*(A 1 r - A 0 r) := hlin r i hi
  split_ifs with hm hz hp
  · subst r
    rw [he,hout 0 (by omega) (-1) (by omega)]
    ring
  · subst r
    rw [he]
    linear_combination hmid / 2
  · subst r
    have ha := hlin 1 a le_rfl
    rw [hout a le_rfl 1 (by omega)] at ha
    rw [he]
    linear_combination -ha
  · by_cases hneg : r < -1
    · by_cases ha : a = 0
      · exact hout i hi r (by omega)
      · rw [he,hout 0 (by omega) r (by omega),hout 1 (by omega) r (by omega)]
        ring
    · by_cases ha : a = 0
      · exact hout i hi r (by omega)
      · have h₁ := hlin r a le_rfl
        have h₂ := hlin r (a-1) (by omega)
        rw [hout a le_rfl r (by omega)] at h₁
        rw [hout (a-1) (by omega) r (by omega),Nat.cast_sub (by omega : 1 ≤ a),
          Nat.cast_one] at h₂
        rw [he]
        linear_combination ((a:k) - (i:k) - 1) * h₁ - ((a:k) - (i:k)) * h₂

/-- Matrix convention: the column is the input monomial. -/
def lieMatrix (a : ℕ) (b c d : k) : Matrix (Fin (a+1)) (Fin (a+1)) k :=
  Matrix.of fun j i =>
    if j.val+1 = i.val then (i.val:k)*b else
    if j.val = i.val then ((i.val:k)-(a:k)/2)*c else
    if j.val = i.val+1 then ((a:k)-(i.val:k))*d else 0

#print axioms parameterLie_diagonals
end
end Buchi.S3
