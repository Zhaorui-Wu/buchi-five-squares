import BranchCubic
open AlgebraicFunctionFields.V Module IntermediateField
open scoped WithZero
noncomputable section
namespace Buchi.S4

variable {k F E : Type} [Field k] [IsAlgClosed k] [CharZero k]
  [Field F] [Algebra k F] [submoduleInProof_4 k F]
  [Field E] [Algebra k E] [submoduleInProof_4 k E]
  [Algebra F E] [IsScalarTower k F E]

namespace Mark
variable (M : Mark k F) {t : E} (ht : t ^ 2 = algebraMap F E M.first)

include ht
omit [IsAlgClosed k] [CharZero k] [submoduleInProof_4 k F] [submoduleInProof_4 k E] in
theorem factors :
    (t - algebraMap k E M.a) * (t + algebraMap k E M.a) =
    algebraMap F E (algebraMap k F M.a * (M.x - algebraMap k F M.a)) := by
  rw [mul_comm, ← sq_sub_sq, ht, first, map_mul, map_mul, map_sub,
    IsScalarTower.algebraMap_apply k F E]
  ring

omit [IsAlgClosed k] [CharZero k] [submoduleInProof_4 k F] [submoduleInProof_4 k E] in
theorem factors_ne : t - algebraMap k E M.a ≠ 0 ∧ t + algebraMap k E M.a ≠ 0 := by
  rw [← mul_ne_zero_iff, M.factors ht]
  exact (map_ne_zero _).mpr (mul_ne_zero ((map_ne_zero _).mpr M.ha) (M.shift_ne _))

/-- The odd locus of the second radicand is precisely the full fibre
over the marked place. This includes the possible zeros over other marks. -/
theorem parity (Q : valuationSubringInProof k E)
    (he : (inclusion k F E).e Q = 1) :
    ((inclusion k F E).finrankBound Q = M.q →
      Q.valuationIdentity (t - algebraMap k E M.a) % 2 = 1) ∧
    ((inclusion k F E).finrankBound Q ≠ M.q →
      Q.valuationIdentity (t - algebraMap k E M.a) % 2 = 0) := by
  let m := inclusion k F E
  let P := m.finrankBound Q
  have hn : t ≠ 0 := by
    intro h
    exact ((map_ne_zero (algebraMap F E)).mpr M.first_ne) (by rw [← ht, h]; simp)
  have hval : Q.valuationIdentity t + Q.valuationIdentity t = P.valuationIdentity M.x := by
    rw [← Q.orderIdentity_2 hn hn, ← pow_two, ht]
    change Q.valuationIdentity (m.φ M.first) = _
    rw [m.valuationIdentityEqComapDistinct, show m.e Q = 1 from he, one_mul, M.valFirst]
  constructor
  · intro h
    have hq : P = M.q := h
    rw [hq, M.pole] at hval
    rw [shiftPole Q (by omega)]
    omega
  · intro h
    have hreg := M.regular P h
    rcases lt_trichotomy (Q.valuationIdentity (t - algebraMap k E M.a)) 0 with hl | hz | hg
    · have h' := shiftPole Q hl (-M.a)
      rw [map_neg, sub_neg_eq_add, sub_add_cancel] at h'
      omega
    · omega
    · have h₂ : -(M.a + M.a) ≠ 0 := neg_ne_zero.mpr (by
        rw [← two_mul]; exact mul_ne_zero two_ne_zero M.ha)
      have hp := shiftUnit Q hg h₂
      rw [map_neg, map_add, sub_neg_eq_add, ← add_assoc, sub_add_cancel] at hp
      have hF := congrArg Q.valuationIdentity (M.factors ht)
      rw [Q.orderIdentity_2 (M.factors_ne ht).1 (M.factors_ne ht).2, hp, add_zero] at hF
      change _ = Q.valuationIdentity (m.φ _) at hF
      rw [m.valuationIdentityEqComapDistinct, show m.e Q = 1 from he, one_mul,
        valuationSubringInProof.orderIdentity_2 _ ((map_ne_zero _).mpr M.ha) (M.shift_ne M.a),
        valuationSubringInProof.algebraMapEqZero, zero_add] at hF
      rw [hF]
      exact M.evenShift P
end Mark

omit [IsAlgClosed k] [CharZero k] [submoduleInProof_4 k E] in
theorem valProd {ι : Type} (s : Finset ι) (z : ι → E)
    (hn : ∀ i, z i ≠ 0) (Q : valuationSubringInProof k E) :
    Q.valuationIdentity (∏ i ∈ s, z i) = ∑ i ∈ s, Q.valuationIdentity (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valuationSubringInProof.valuationIdentity]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      Q.orderIdentity_2 (hn i) (Finset.prod_ne_zero_iff.mpr (fun j _ => hn j)), ih]

/-- Nonempty deduplicated product of the second radicands over the
unramified first compositum. A place over any retained mark works. -/
theorem productOdd {ι : Type} [Fintype ι] (M : ι → Mark k F)
    (hd : Function.Injective (fun i => (M i).q)) (t : ι → E)
    (ht : ∀ i, t i ^ 2 = algebraMap F E (M i).first)
    (he : ∀ Q, (inclusion k F E).e Q = 1) (i : ι) :
    ∃ Q : valuationSubringInProof k E, Q.valuationIdentity
      (∏ j, (t j - algebraMap k E (M j).a)) % 2 = 1 := by
  classical
  obtain ⟨Q,hQ⟩ := (inclusion k F E).surjectiveFinrankBound_2 (M i).q
  refine ⟨Q, ?_⟩
  rw [valProd _ _ (fun j => ((M j).factors_ne (ht j)).1),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h₁ := ((M i).parity (ht i) Q (he Q)).1 hQ
  have h₂ : (2:ℤ) ∣ ∑ j ∈ Finset.univ.erase i,
      Q.valuationIdentity (t j - algebraMap k E (M j).a) := by
    apply Finset.dvd_sum
    intro j hj
    exact Int.dvd_of_emod_eq_zero (((M j).parity (ht j) Q (he Q)).2
      (fun hj' => (Finset.mem_erase.mp hj).1 (hd (hj'.symm.trans hQ))))
  omega

#print axioms productOdd
end Buchi.S4
