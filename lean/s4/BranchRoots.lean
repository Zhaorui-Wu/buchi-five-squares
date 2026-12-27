import BranchPoint
open AlgebraicFunctionFields.V Module
noncomputable section
namespace Buchi.S4.Mark

variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F] (M : Mark k F)

/-- On a genus-one field the double zeros of x−c occur only over the
three explicitly given roots. No smoothness or ramification theorem is
assumed of the chosen model. -/
theorem doubleRoot (hg : genusImpl k F = 1) (P : valuationSubringInProof k F) (hne : P ≠ M.q)
    {c : k} (hx : 2 ≤ P.valuationIdentity (M.x - algebraMap k F c)) :
    c = 0 ∨ c = M.a ∨ c = M.b := by
  by_contra! hb
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (c * (c-M.a) * (c-M.b)) zero_lt_two
  have hdn : d ≠ 0 := by
    intro he
    have h0 := mul_ne_zero (mul_ne_zero hb.1 (sub_ne_zero.mpr hb.2.1)) (sub_ne_zero.mpr hb.2.2)
    exact h0 (by rw [← hd, he]; simp)
  let C := algebraMap k F c
  let A := algebraMap k F M.a
  let B := algebraMap k F M.b
  let w := (M.x - A) * (M.x - B) + C * (M.x - B) + C * (C - A)
  have he : (M.y - algebraMap k F d) * (M.y + algebraMap k F d) = (M.x - C) * w := by
    rw [mul_comm, ← sq_sub_sq, M.cubic, ← map_pow, hd, map_mul, map_mul, map_sub, map_sub]
    unfold w C A B
    ring
  have hp : M.y + algebraMap k F d ≠ 0 := by
    simpa using M.yShift_ne (-d)
  have hn : w ≠ 0 := right_ne_zero_of_mul (he ▸ mul_ne_zero (M.yShift_ne d) hp)
  have hw : 0 ≤ P.valuationIdentity w := by
    have hx' := (P.vAddIffValuation _).mp (M.regular P hne)
    have hc : P.1 C ≤ 1 := algebraMapLeOne P c
    have ha : P.1 A ≤ 1 := algebraMapLeOne P M.a
    have hb' : P.1 B ≤ 1 := algebraMapLeOne P M.b
    apply (P.vAddIffValuation _).mpr
    unfold w
    refine P.1.map_add_le (P.1.map_add_le ?_ ?_) ?_ <;> rw [map_mul]
    · exact mul_le_one' (P.1.map_sub_le hx' ha) (P.1.map_sub_le hx' hb')
    · exact mul_le_one' hc (P.1.map_sub_le hx' hb')
    · exact mul_le_one' hc (P.1.map_sub_le hc ha)
  have h := congrArg P.valuationIdentity he
  rw [P.orderIdentity_2 (M.yShift_ne d) hp, P.orderIdentity_2 (M.shift_ne c) hn] at h
  by_cases hpos : 0 < P.valuationIdentity (M.y - algebraMap k F d)
  · have h₂ : -(d + d) ≠ 0 := neg_ne_zero.mpr (by
      rw [← two_mul]; exact mul_ne_zero two_ne_zero hdn)
    have hunit := shiftUnit P hpos h₂
    rw [map_neg, map_add, sub_neg_eq_add, ← add_assoc, sub_add_cancel] at hunit
    exact M.notBoth hg P hne hx (d := d) (by omega)
  · exact M.notBoth hg P hne hx (d := -d) (by rw [map_neg, sub_neg_eq_add]; omega)

#print axioms doubleRoot
end Buchi.S4.Mark
