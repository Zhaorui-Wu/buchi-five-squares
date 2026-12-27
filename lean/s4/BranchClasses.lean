import BranchRoots
open AlgebraicFunctionFields.V Module
noncomputable section
namespace Buchi.S4.Mark

variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F] (M : Mark k F)

/-- The four explicit representatives for even squareclasses. -/
def representatives : Finset F := by
  classical
  exact {1, M.x, M.x - algebraMap k F M.a, M.x - algebraMap k F M.b}

omit [CharZero k] [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem reps_card : M.representatives.card ≤ 4 := by
  classical
  unfold representatives
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))))

omit [CharZero k] in
theorem reduceEven (hg : genusImpl k F = 1) {f : F} (hn : f ≠ 0)
    (he : ∀ P : valuationSubringInProof k F, P.valuationIdentity f % 2 = 0) :
    ∃ z : F, z ≠ 0 ∧ ∀ P : valuationSubringInProof k F,
      -((Finsupp.single M.q (2:ℤ)) P) ≤ P.valuationIdentity (f * z ^ 2) ∧
      P.valuationIdentity (f * z ^ 2) % 2 = 0 := by
  let H := halfDiv k f
  have hd : H + H = natDegreeBound k f := by
    ext P
    rw [Finsupp.add_apply, show H P = _ from halfDiv_apply P f, valuationIdentityIdentity_3]
    have := he P
    omega
  have hdeg := congrArg Finsupp.degree hd
  rw [map_add, pderivLeTotalDegree] at hdeg
  have hq : (H + mvPolynomialEqAeval M.q).degree = 1 := by
    rw [map_add, Finsupp.degree_single]
    omega
  have hr := genusOneDimension (H + mvPolynomialEqAeval M.q) hg (by omega)
  obtain ⟨z,hz,hz'⟩ := yMembership_8
    (show 0 < canonicalHeights_2 (H + mvPolynomialEqAeval M.q) by omega)
  refine ⟨z,hz',fun P => ?_⟩
  have h := (valuationIdentityIff_3 hz').mp hz P
  rw [Finsupp.add_apply, show H P = _ from halfDiv_apply P f] at h
  rw [pow_two, P.orderIdentity_2 hn (mul_ne_zero hz' hz'), P.orderIdentity_2 hz' hz']
  have := he P
  by_cases e : P = M.q
  · subst P
    rw [Finsupp.single_eq_same] at h ⊢
    omega
  · rw [Finsupp.single_eq_of_ne e] at h ⊢
    omega

theorem reducedForm (hg : genusImpl k F = 1) {g : F} (hn : g ≠ 0)
    (he : ∀ P : valuationSubringInProof k F,
      -((Finsupp.single M.q (2:ℤ)) P) ≤ P.valuationIdentity g ∧ P.valuationIdentity g % 2 = 0) :
    ∃ r ∈ M.representatives, ∃ a : k, algebraMap k F a * r = g := by
  classical
  have ho (P : valuationSubringInProof k F) (h : P ≠ M.q) : 0 ≤ P.valuationIdentity g := by
    simpa [h] using (he P).1
  by_cases h : g ∈ Set.range (algebraMap k F)
  · obtain ⟨a,ha⟩ := h
    exact ⟨1,by simp [representatives],a,by simpa⟩
  obtain ⟨P,hP⟩ := existsHeightOneSpectrumAsIdeal (transcendentalIffRange.mpr h) 0
  rw [map_zero, sub_zero, ← P.valuationIdentityPos hn] at hP
  have hne : P ≠ M.q := by
    intro heq
    subst P
    have hg' : g ∈ pImpl (mvPolynomialEqAeval M.q) := by
      rw [valuationIdentityIff_3 hn]
      intro R
      by_cases hr : R = M.q
      · subst R; rw [Finsupp.single_eq_same]; omega
      · simpa [hr] using ho R hr
    have h₁ : (1:F) ∈ pImpl (mvPolynomialEqAeval M.q) :=
      withZeroExpLeExpLe (Finsupp.single_nonneg.2 zero_le_one) (withZeroIff.mpr (by simp))
    obtain ⟨a,ha⟩ := rrLine hg (Finsupp.degree_single M.q 1) h₁ hg' one_ne_zero
    exact h ⟨a, by simpa using ha⟩
  let c := P.ev M.x
  have hz : 0 < P.valuationIdentity (M.x - algebraMap k F c) :=
    (P.valuationIdentityPos (M.shift_ne c)).mpr
      (P.specMapIdentity ((P.vAddIffValuation _).mp (M.regular P hne)))
  have hd : (Finsupp.single M.q (2:ℤ) - Finsupp.single P 1).degree = 1 := by
    rw [map_sub, Finsupp.degree_single, Finsupp.degree_single]; decide
  have hxp := (shiftPole M.q (show M.q.valuationIdentity M.x < 0 by rw [M.pole]; decide) c).trans M.pole
  have hgp := (he M.q).1
  rw [Finsupp.single_eq_same] at hgp
  obtain ⟨a,ha⟩ := rrLine hg hd
    (poleMem hne (M.shift_ne c) hxp.ge hz (fun R h => regularShift R (M.regular R h) c))
    (poleMem hne hn hgp hP ho) (M.shift_ne c)
  have ha' : algebraMap k F a ≠ 0 := left_ne_zero_of_mul (ha ▸ hn)
  have hv := congrArg P.valuationIdentity ha
  rw [P.orderIdentity_2 ha' (M.shift_ne c), P.algebraMapEqZero] at hv
  have := (he P).2
  have hc := M.doubleRoot hg P hne (c := c) (by omega)
  refine ⟨M.x - algebraMap k F c, ?_, a, ha⟩
  rcases hc with hc|hc|hc <;> simp [representatives, hc]

/-- Every nonzero even-divisor function differs by a square from one of
at most four explicit representatives. No Picard-group input. -/
theorem fourClasses (hg : genusImpl k F = 1) {f : F} (hn : f ≠ 0)
    (he : ∀ P : valuationSubringInProof k F, P.valuationIdentity f % 2 = 0) :
    ∃ r ∈ M.representatives, ∃ w : F, f = w ^ 2 * r := by
  obtain ⟨z,hz,hh⟩ := M.reduceEven hg hn he
  obtain ⟨r,hr,a,ha⟩ := M.reducedForm hg (mul_ne_zero hn (pow_ne_zero 2 hz)) hh
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a zero_lt_two
  refine ⟨r,hr,algebraMap k F b / z,?_⟩
  rw [div_pow, ← map_pow, hb, div_mul_eq_mul_div, ha, mul_div_cancel_right₀ _ (pow_ne_zero 2 hz)]

#print axioms fourClasses
end Buchi.S4.Mark
