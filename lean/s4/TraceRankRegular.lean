import TraceRankCharts

open AlgebraicFunctionFields.V IntermediateField Polynomial
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {k F : Type} [Field k] [Field F] [Algebra k F] {a f : F}

theorem invTranscendental (ht : Transcendental k a) : Transcendental k a⁻¹ :=
  fun h => ht (IsAlgebraic.inv_iff.mp h)

theorem invAdjoin (k : Type) [Field k] [Algebra k F] (a : F) : k⟮a⁻¹⟯ = k⟮a⟯ := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self k a))
  · exact adjoin_simple_le_iff.mpr (by simpa using inv_mem (mem_adjoin_simple_self k a⁻¹))

variable [IsAlgClosed k] [submoduleInProof_4 k F] {q : valuationSubringInProof k F}

/-- A pole of the projection at q absorbs the allowed pole of f at q
on passage to the inverse chart. Away from q both factors are regular. -/
theorem integralAt_rr_inv {r : ℕ} (ht : Transcendental k a)
    (hq : q.valuationIdentity a < 0) (hf : f ∈ pImpl (Finsupp.single q (r:ℤ))) :
    IntegralAt k a⁻¹ (a⁻¹ ^ r * f) := by
  intro _ hev
  apply integral_of_regular hev (invTranscendental ht)
  intro P hp
  by_cases h : f = 0
  · rw [h,mul_zero]
    exact (P.vAddIffValuation _).mpr (by simp)
  have hval := (valuationIdentityIff_3 h).mp hf P
  rw [P.orderIdentity_2 (pow_ne_zero _ (inv_ne_zero ht.ne_zero)) h,
    ← zpow_natCast,P.valuationIdentityIdentity]
  by_cases he : P = q
  · subst P
    rw [Finsupp.single_eq_same] at hval
    have hi : q.valuationIdentity a⁻¹ = -q.valuationIdentity a := by
      rw [← zpow_neg_one,q.valuationIdentityIdentity,neg_one_mul]
    have hb := le_mul_of_one_le_right (Int.natCast_nonneg r)
      (show 1 ≤ q.valuationIdentity a⁻¹ by omega)
    omega
  · rw [Finsupp.single_eq_of_ne he,neg_zero] at hval
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) hp) hval

#print axioms integralAt_rr_inv
end Buchi.S4.Window.NF.RR
