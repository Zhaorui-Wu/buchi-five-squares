import MakeMark

open AlgebraicFunctionFields.V Module IntermediateField
noncomputable section
namespace Buchi.S4

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F]

/-- A unique pole of exact order n computes the degree over the generated subfield. -/
theorem uniquePoleDegree (q : valuationSubringInProof k F) {f : F} {n : ℕ}
    (hn : 0 < n) (hp : q.valuationIdentity f = -(n : ℤ))
    (ho : ∀ P : valuationSubringInProof k F, P ≠ q → 0 ≤ P.valuationIdentity f) :
    finrank k⟮f⟯ F = n := by
  have ht : Transcendental k f := by
    apply transcendentalIffRange.mpr
    rintro ⟨a,rfl⟩
    rw [q.algebraMapEqZero] at hp
    omega
  have hd : (natDegreeBound k f)⁻ = Finsupp.single q (n : ℤ) := by
    ext P
    change (natDegreeBound k f P)⁻ = _
    rw [valuationIdentityIdentity_3]
    by_cases h : P = q
    · subst P
      rw [hp, Finsupp.single_eq_same]
      simp
    · rw [Finsupp.single_eq_of_ne h, negPart_eq_zero.mpr (ho P h)]
  have e := degreeEqFinrank ht
  rw [hd, Finsupp.degree_single] at e
  exact_mod_cast e.symm

/-- Geometric birationality of the marked cubic: the residual index
divides both 2 and 3. This applies to every mark. -/
theorem Mark.generates (M : Mark k F) : k⟮M.x, M.y⟯ = ⊤ := by
  have hx : finrank k⟮M.x⟯ F = 2 := uniquePoleDegree M.q (by decide) M.pole M.regular
  have hy : finrank k⟮M.y⟯ F = 3 := uniquePoleDegree M.q (by decide) M.yPole M.yRegular
  have hx' : k⟮M.x⟯ ≤ k⟮M.x, M.y⟯ := adjoin.mono _ _ _ (by simp)
  have hy' : k⟮M.y⟯ ≤ k⟮M.x, M.y⟯ := adjoin.mono _ _ _ (by simp)
  have h := Nat.dvd_gcd (finrank_dvd_of_le_left hx') (finrank_dvd_of_le_left hy')
  rw [hx,hy] at h
  exact finrank_eq_one_iff_eq_top.mp (Nat.eq_one_of_dvd_one h)

#print axioms Mark.generates
end Buchi.S4
