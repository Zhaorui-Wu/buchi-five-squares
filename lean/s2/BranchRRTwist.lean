import P.NumberFieldHouses.PlaneModels.SingleNonnegWithZero

/-! A nonspecial twist of degree genus minus one, obtained by cutting
a complete large system at a succession of points away from its base locus.
Only the eventual Riemann--Roch formula is used. -/
open AlgebraicFunctionFields.V Module
namespace Buchi.S2
noncomputable section

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    [submoduleInProof_4 k F]

private theorem rr_cut {A : Dv k F} (h : 0 < canonicalHeights_2 A) :
    ∃ B : Dv k F, B.degree = A.degree - 1 ∧ canonicalHeights_2 B < canonicalHeights_2 A := by
  classical
  obtain ⟨f,hf,hne⟩ := yMembership_8 h
  obtain ⟨p,hp⟩ := Infinite.exists_notMem_finset (natDegreeBound k f + A).support
  let B := A - mvPolynomialEqAeval p
  have hd : B.degree = A.degree - 1 := by rw [show B = _ from rfl,map_sub,Finsupp.degree_single]
  have hb : B ≤ A := sub_le_self _ (Finsupp.single_nonneg.mpr (by norm_num))
  have hlt : pImpl B < pImpl A := by
    refine lt_of_le_not_ge (fun _ hx => withZeroExpLeExpLe hb hx) ?_
    intro hs
    have hv := (addIff_4 hne).mp (hs hf)
    rw [show B = A - mvPolynomialEqAeval p from rfl,← add_sub_assoc,sub_nonneg] at hv
    have hq := hv p
    rw [Finsupp.single_eq_same,Finsupp.notMem_support_iff.mp hp] at hq
    omega
  exact ⟨B,hd,Submodule.finrank_lt_finrank_of_lt hlt⟩

theorem rrTwist_exists (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    [submoduleInProof_4 k F] :
    ∃ U : Dv k F, U.degree = (genusImpl k F : ℤ) - 1 ∧ pImpl U = ⊥ := by
  suffices h : ∀ n : ℕ, ∀ A : Dv k F, canonicalHeights_2 A = n →
      (n:ℤ) + genusImpl k F = A.degree + 1 →
      ∃ U : Dv k F, U.degree = (genusImpl k F : ℤ) - 1 ∧ pImpl U = ⊥ by
    obtain ⟨N,hN⟩ := genusGenus (k := k) (F := F)
    obtain ⟨p⟩ : Nonempty (valuationSubringInProof k F) := inferInstance
    exact h _ (Finsupp.single p N) rfl (hN _ (Finsupp.degree_single p N).ge)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hn hd
    by_cases hz : n = 0
    · refine ⟨A,by omega,?_⟩
      symm
      apply Submodule.eq_of_le_of_finrank_eq bot_le
      rw [finrank_bot]
      exact (hn.trans hz).symm
    obtain ⟨B,hb,hs⟩ := rr_cut (A:=A) (by omega)
    have hm := degreeLeGenus B
    exact ih (canonicalHeights_2 B) (by omega) B rfl (by omega)

theorem rrTwist_rank {U S : Dv k F} (hd : U.degree = (genusImpl k F : ℤ) - 1)
    (hu : pImpl U = ⊥) {f : F} (hf : f ≠ 0) (hm : f ∈ pImpl S) :
    (finrank k (pImpl (S+U)) : ℤ) = S.degree := by
  have he : (canonicalHeights_2 U : ℤ) + genusImpl k F = U.degree + 1 := by
    rw [canonicalHeights_2,hu,finrank_bot]
    omega
  have ha : U ≤ S + U + natDegreeBound k f := by
    rw [add_right_comm,add_comm S]
    exact le_add_of_nonneg_left ((addIff_4 hf).mp hm)
  have hh := canonicalHeightsEqDegree_2 ha he
  rw [canonicalHeightsIdentity_5 (submoduleSubsetSpanMem_7 f),
    map_add,pderivLeTotalDegree,map_add] at hh
  change (canonicalHeights_2 (S+U) : ℤ) = _
  omega

#print axioms rrTwist_exists
#print axioms rrTwist_rank
end
end Buchi.S2
