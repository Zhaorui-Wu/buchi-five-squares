import BranchModel
import BranchResidue
import BranchPoleRank

open AlgebraicFunctionFields.V MordellPlaneCurves.Arithmetic.PlaneModel
open MvPolynomial IntermediateField Buchi.S3.Param Buchi.S5
namespace Buchi.S2
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Poly" => MvPolynomial (Fin 5) ℚ
variable {D : Type} [Field D] [CharZero D] [Algebra AA D]
    {E : Type} [Field E] [CharZero E] {a : Fin 5 → E} {Y : Roots} {H : ℕ}
    {b : Fin 5 → D}

theorem CurveRoom.branch_function (c : CurveRoom a Y H)
    (he : ∀ F : Poly, aeval a F = 0 ↔ aeval b F = 0)
    (hd : ∀ i : Fin 5, (i = 0 ∨ i = 1) → Transcendental AA (b i) →
      FiniteDimensional AA⟮b i⟯ D) : submoduleInProof_4 AA D := by
  obtain ⟨i,hidx,hi⟩ : ∃ i, (i = 0 ∨ i = 1) ∧ Transcendental ℤ (a i) :=
    c.nonconstant.elim (fun h => ⟨0,.inl rfl,h⟩) (fun h => ⟨1,.inr rfl,h⟩)
  have ht : Transcendental ℚ (b i) := by
    rintro ⟨p,hp,h⟩
    apply hi
    apply (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr
    refine ⟨p,hp,?_⟩
    have hf := he (Polynomial.aeval (X i : Poly) p)
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, aeval_X, aeval_X] at hf
    exact hf.mpr h
  exact ⟨b i,ht.extendScalars AA,hd i hidx (ht.extendScalars AA)⟩

#print axioms CurveRoom.branch_function
end
end Buchi.S2
