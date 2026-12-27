import MakeMark

/-! §4.2. Regularity over the affine line and integrality of the
    Riemann–Roch spaces used for the marked cubic. -/
open AlgebraicFunctionFields.V Polynomial
namespace Buchi.S4
noncomputable section

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F] [Algebra k[X] F] {a f : F}

/-- The valuative integrality criterion is stated over the image of k[X].
    Pull it back to the specified polynomial algebra structure. -/
theorem integral_of_regular
    (hev : ∀ p, algebraMap k[X] F p = aeval a p) (ht : Transcendental k a)
    (hf : ∀ P : valuationSubringInProof k F, 0 ≤ P.valuationIdentity a →
      0 ≤ P.valuationIdentity f) : IsIntegral k[X] f := by
  let A := (aeval (R := k) a).range
  have ha : a ∈ A := ⟨X, aeval_X a⟩
  have hA : IsIntegral A f := by
    apply isIntegralInProof_8 A _ ⟨a, ha, ht⟩
    intro P hP
    exact (P.vAddIffValuation _).mp (hf P ((P.vAddIffValuation _).mpr (hP a ha)))
  let _ : Algebra k[X] A := (aeval (R := k) a).rangeRestrict.toRingHom.toAlgebra
  have : IsScalarTower k[X] A F := IsScalarTower.of_algebraMap_eq hev
  have : Algebra.IsIntegral k[X] A :=
    Algebra.isIntegral_of_surjective (aeval (R := k) a).rangeRestrict_surjective
  exact isIntegral_trans f hA

/-- No pole of f lies above a finite point of the chosen coordinate. -/
theorem integral_of_pole_support
    (hev : ∀ p, algebraMap k[X] F p = aeval a p) (ht : Transcendental k a)
    (hf : (natDegreeBound k f)⁻.support ⊆ (natDegreeBound k a)⁻.support) :
    IsIntegral k[X] f := by
  apply integral_of_regular hev ht
  intro P hP
  have h (x : F) : P ∉ (natDegreeBound k x)⁻.support ↔ 0 ≤ P.valuationIdentity x := by
    rw [Finsupp.notMem_support_iff]
    change (natDegreeBound k x P)⁻ = 0 ↔ _
    rw [negPart_eq_zero, valuationIdentityIdentity_3]
  exact (h f).mp fun hm => (h a).mpr hP (hf hm)

theorem integral_of_rr {q : valuationSubringInProof k F} {n : ℤ}
    (hev : ∀ p, algebraMap k[X] F p = aeval a p) (hp : q.valuationIdentity a < 0)
    (hf : f ∈ pImpl (Finsupp.single q n)) : IsIntegral k[X] f := by
  have ht : Transcendental k a := by
    apply transcendentalIffRange.mpr
    rintro ⟨c,rfl⟩
    rw [q.algebraMapEqZero] at hp
    exact lt_irrefl _ hp
  apply integral_of_regular hev ht
  intro P hP
  have hne : P ≠ q := by rintro rfl; exact hp.not_ge hP
  apply (P.vAddIffValuation _).mpr
  simpa [hne] using withZeroIff.mp hf P

#print axioms integral_of_pole_support
#print axioms integral_of_rr
end
end Buchi.S4
