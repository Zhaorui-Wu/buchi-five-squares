import FourQuartet

namespace Buchi.S2

/-- The duplication height test evaluated at a signed integer quartet.
    The initial pair in the doubling sequence is computed, not assumed. -/
theorem four_integer_gap (r : FourKind) (a u v b t : ℤ)
    (hu : u^2 = a^2 + t) (hv : v^2 = a^2 + r.j*t) (hb : b^2 = a^2 + r.last*t)
    (ht : t ≠ 0) :
    Real.log 3 ≤ r.height a b :=
  four_height_gap r a u v b t (by exact_mod_cast hu) (by exact_mod_cast hv)
    (by exact_mod_cast hb) (by exact_mod_cast ht)

/-- In a primitive progression, a common multiplier of two terms
    divides the difference of their indices. No sign condition is needed. -/
theorem four_index_dvd (A B : ℤ) (d z : Fin 5 → ℤ) (h : IsCoprime A B)
    (he : ∀ i, A + (i.val:ℤ)*B = d i * (z i)^2) :
    ∀ i j, d i = d j → d i ∣ (j.val:ℤ) - i.val := by
  intro i j hij
  have hm (i : Fin 5) : d i ∣ A + (i.val:ℤ)*B := ⟨_,he i⟩
  have hp := IsCoprime.of_isCoprime_of_dvd_left (h.add_mul_right_left (i.val:ℤ)) (hm i)
  apply hp.dvd_of_dvd_mul_right
  rw [show ((j.val:ℤ)-i.val)*B = (A+j.val*B)-(A+i.val*B) by ring]
  exact dvd_sub (hij.symm ▸ hm j) (hm i)

theorem four_repeat_bound (d : Fin 5 → ℤ) (b : ℤ)
    (h : ∀ i j, d i = d j → d i ∣ (j.val:ℤ) - i.val)
    (hb : ∃ i j, i ≠ j ∧ d i = b ∧ d j = b) : |b| ≤ 4 := by
  obtain ⟨i,j,hij,rfl,hj⟩ := hb
  have hn : (j.val:ℤ) - i.val ≠ 0 := by omega
  have hd := (abs_dvd_abs _ _).mpr (h i j hj.symm)
  exact (Int.le_of_dvd (abs_pos.mpr hn) hd).trans (abs_le.mpr ⟨by omega, by omega⟩)

theorem four_odd (A B : ℤ) (h : IsCoprime A B) : A % 2 = 1 ∨ B % 2 = 1 := by
  by_contra! ht
  have ha : 2 ∣ A := by omega
  have hb : 2 ∣ B := by omega
  have hu : IsUnit (2:ℤ) := h.isUnit_of_dvd' ha hb
  exact (by decide : ¬IsUnit (2:ℤ)) hu

#print axioms four_integer_gap
#print axioms four_index_dvd
#print axioms four_repeat_bound
#print axioms four_odd
end Buchi.S2
