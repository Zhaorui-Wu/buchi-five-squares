import PrimitiveMonic

open Module AlgebraicFunctionFields.V IntermediateField Polynomial
namespace Buchi.S4
variable {k R : Type} [Field k] [Field R] [Algebra k R] {a r : R}

theorem poleTranscendental [IsAlgClosed k] (Q : valuationSubringInProof k R)
    (hq : Q.valuationIdentity a < 0) : Transcendental k a := by
  intro ha
  have : FiniteDimensional k k⟮a⟯ := adjoin.finiteDimensional ha.isIntegral
  have h : a ∈ k⟮a⟯ := mem_adjoin_simple_self _ _
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic k⟮a⟯] at h
  obtain ⟨c,rfl⟩ := h
  exact (Q.algebraMapEqZero c).not_lt hq

theorem monicRank {m : ℕ} (p : Fin m → Polynomial k)
    (he : r ^ m + ∑ i : Fin m, aeval a (p i) * r ^ i.val = 0)
    (hg : k⟮a,r⟯ = ⊤) : finrank k⟮a⟯ R ≤ m := by
  have hm : 0 < m := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    simp at he
  let c (i : Fin m) := aeval (AdjoinSimple.gen k a) (p i)
  let q : Polynomial k⟮a⟯ := ∑ i, C (c i) * X ^ i.val
  have hq : q.natDegree < m := by
    refine Nat.lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) (Nat.sub_lt hm
      (by decide : 0 < 1))
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]; omega
  let f : Polynomial k⟮a⟯ := X ^ m + q
  have hf : f.natDegree = m := by
    rw [show f = X ^ m + q from rfl, natDegree_add_eq_left_of_natDegree_lt
      (by rwa [natDegree_X_pow]), natDegree_X_pow]
  have hn : f ≠ 0 := by intro h; rw [h,natDegree_zero] at hf; omega
  have hr : aeval r f = 0 := by
    have hv : ∀ i, algebraMap k⟮a⟯ R (c i) = aeval a (p i) := by
      intro i
      simp [c, aeval_eq_sum_range, Algebra.smul_def]
    simp only [f,q,map_add,map_sum,map_mul,map_pow,aeval_X,aeval_C,hv]
    exact he
  have ha : IsAlgebraic k⟮a⟯ r := ⟨_,hn,hr⟩
  have hd := adjoin.finrank ha.isIntegral
  rw [← adjoin_simple_adjoin_simple, restrictScalars_eq_top_iff] at hg
  rw [hg, IntermediateField.finrank_top'] at hd
  rw [hd]
  exact (natDegree_le_of_dvd (minpoly.dvd _ _ hr) hn).trans_eq hf

#print axioms monicRank
end Buchi.S4
