import BranchLayer
open AlgebraicFunctionFields.V Module IntermediateField
open scoped WithZero
noncomputable section
namespace Buchi.S4

variable {k F E : Type} [Field k] [IsAlgClosed k] [CharZero k]
  [Field F] [Algebra k F] [submoduleInProof_4 k F]
  [Field E] [Algebra k E] [submoduleInProof_4 k E]
  {m : EncPrimrecCondition k F k E} {u : E} {f : F} {H : Dv k F}

/-- At a place of even order the quadratic map has index one. In the
cancellation case the trace dominates the uniformizer, so its conjugate
has the order of the trace; use the norm to return downstairs. -/
theorem evenIndex (A : Layer m u f H) (Q : valuationSubringInProof k E)
    (h : (m.finrankBound Q).valuationIdentity f % 2 = 0) :
    m.e Q = 1 := by
  have hd (a : F) : m.e Q ∣ Q.valuationIdentity (m.φ a) := by
    rw [m.valuationIdentityEqComapDistinct]
    exact dvd_mul_right _ _
  have hu : m.e Q ∣ Q.valuationIdentity u := by
    have hsq := Q.orderIdentity_2 A.nonzero A.nonzero
    rw [A.sq, m.valuationIdentityEqComapDistinct] at hsq
    have he : (m.finrankBound Q).valuationIdentity f =
        2 * ((m.finrankBound Q).valuationIdentity f / 2) := by omega
    rw [he] at hsq
    refine ⟨(m.finrankBound Q).valuationIdentity f / 2, ?_⟩
    linarith
  have goal (d : m.e Q ∣ Q.valuationIdentity Q.u) : m.e Q = 1 := by
    rw [Q.withZeroIdentity.2.1] at d
    have := Int.le_of_dvd (by decide : (0:ℤ) < 1) d
    have := m.valuePos Q
    omega
  apply goal
  obtain ⟨⟨a,b⟩, hab⟩ := A.basis.surjective Q.u
  rw [A.decomp] at hab
  rcases lt_trichotomy (Q.1 (m.φ a)) (Q.1 Q.u) with hl | he | hg
  · have h₁ : Q.1 (u * m.φ b) = Q.1 Q.u := by
      rw [show u * m.φ b = Q.u - m.φ a by rw [← hab, add_sub_cancel_left]]
      exact Q.1.map_sub_eq_of_lt_left hl
    have hb : m.φ b ≠ 0 := by
      intro hb
      rw [hb, mul_zero, map_zero] at h₁
      exact (map_ne_zero Q.1 |>.2 Q.withZeroIdentity.2.2) h₁.symm
    have h₂ : Q.valuationIdentity (u * m.φ b) = Q.valuationIdentity Q.u := by
      simp only [valuationSubringInProof.valuationIdentity, h₁]
    rw [← h₂, Q.orderIdentity_2 A.nonzero hb]
    exact dvd_add hu (hd b)
  · simpa only [valuationSubringInProof.valuationIdentity, he] using hd a
  · have h₂ : Q.1 (2 : E) = 1 := by
      rw [← one_add_one_eq_two, ← map_one (algebraMap k E), ← map_add]
      exact Q.2.2 _ (by norm_num)
    have hc : Q.1 (A.conj Q.u) = Q.1 (m.φ a) := by
      have h₀ : A.conj Q.u = 2 * m.φ a - Q.u := by
        rw [← hab, map_add, map_mul, A.fix, A.fix, A.neg]
        ring
      rw [h₀, Q.1.map_sub_eq_of_lt_left (by rw [map_mul, h₂, one_mul]; exact hg),
        map_mul, h₂, one_mul]
    have hnorm : Q.u * A.conj Q.u = m.φ (a*a - f*(b*b)) := by
      rw [← hab, map_add, map_mul, A.fix, A.fix, A.neg, map_sub,
        map_mul, map_mul, map_mul, ← A.sq]
      ring
    have dv := hd (a*a - f*(b*b))
    rw [← hnorm, Q.orderIdentity_2 Q.withZeroIdentity.2.2
      ((map_ne_zero _).2 Q.withZeroIdentity.2.2)] at dv
    have dc : m.e Q ∣ Q.valuationIdentity (A.conj Q.u) := by
      simp only [valuationSubringInProof.valuationIdentity, hc]
      exact hd a
    exact (dvd_add_left dc).mp dv

#print axioms evenIndex
end Buchi.S4
