import Std

namespace Buchi.S5

/-- Replacing the multiplier by its least nonnegative residue leaves all
moments unchanged; the same quotient corrects every auxiliary coefficient. -/
theorem moment_reduce (D : Nat) (t u y : Int) (v w : Nat → Int)
    (ht : 0 < t)
    (heq : ∀ j ≤ 2*D, v j = u*y^j + t*w j)
    (hv : ∀ j ≤ 2*D, ((v j).natAbs : Int) ≤ t) :
    ∃ u' : Int, 0 ≤ u' ∧ u' < t ∧ ∃ w' : Nat → Int, ∀ j ≤ 2*D,
      v j = u'*y^j + t*w' j ∧ (w' j).natAbs ≤ 1 + y.natAbs^j := by
  have h0 := Int.emod_nonneg u (show t ≠ 0 by omega)
  have hlt := Int.emod_lt_of_pos u ht
  let w' := fun j : Nat => u / t * y^j + w j
  refine ⟨u % t, h0, hlt, w', ?_⟩
  intro j hj
  have h : v j = u % t * y^j + t*w' j := by
    unfold w'
    rw [heq j hj, Int.mul_add, ← Int.add_assoc, ← Int.mul_assoc t,
      ← Int.add_mul, Int.emod_add_mul_ediv]
  refine ⟨h, Nat.le_of_mul_le_mul_left ?_ (show 0 < t.natAbs by omega)⟩
  have h1 : (v j).natAbs ≤ t.natAbs := by have := hv j hj; omega
  have h2 : (u % t).natAbs ≤ t.natAbs := by omega
  have h3 : t*w' j = v j - u % t * y^j := by omega
  calc
    _ = (v j - u % t * y^j).natAbs := by rw [← Int.natAbs_mul, h3]
    _ ≤ (v j).natAbs + (u % t * y^j).natAbs := Int.natAbs_sub_le _ _
    _ ≤ t.natAbs * (1 + y.natAbs^j) := by
      rw [Int.natAbs_mul, Int.natAbs_pow, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add h1 (Nat.mul_le_mul_right _ h2)

#print axioms moment_reduce
end Buchi.S5
