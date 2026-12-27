import PrimitiveBasis
import PrimitiveTuple
open MordellPlaneCurves.Arithmetic.PlaneModel
open Module IntermediateField NumberField MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF

local notation "AA" => AlgebraicNumbers

/-- A scalar estimate usable after any further extension of the sample
field. No fixed common field is required of the caller. -/
def scalarBound (z : AA) (Y : ℝ) : Prop :=
  ∀ (L : IntermediateField ℚ AA) [NumberField L] (t : L), (t : AA) = z →
    absoluteLogHeight t ≤ Y

theorem commonField {A : Type} [Finite A] (f : A → AA) :
    ∃ (L : IntermediateField ℚ AA) (_ : NumberField L), ∀ i, f i ∈ L := by
  let L := adjoin ℚ (Set.range f)
  have : FiniteDimensional ℚ L :=
    finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  exact ⟨L,⟨⟩,fun i => subset_adjoin _ _ ⟨i,rfl⟩⟩

theorem conjugateTuple {E A : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [Fintype A] (b : Basis A ℚ E) {Y : ℝ} (hy : 0 ≤ Y)
    (ha : ∀ σ : E →+* ℂ, ∀ i, ‖σ (b i)‖ ≤ Real.exp Y)
    (hint : ∀ i, IsIntegral ℤ (b i))
    {L : IntermediateField ℚ AA} [NumberField L] (B : A × (E →ₐ[ℚ] AA) → L)
    (hb : ∀ p, (B p : AA) = p.2 (b p.1)) : tuple B ≤ Y := by
  apply integralBasisBound B hy
  · intro σ p
    let : Algebra L ℂ := σ.toAlgebra
    have : Algebra.IsAlgebraic L AA := Algebra.IsAlgebraic.tower_top (K := ℚ) L
    let e : AA →ₐ[L] ℂ := IsAlgClosed.lift
    have h : e (B p) = σ (B p) := e.commutes _
    rw [← h,hb]
    exact ha (e.toRingHom.comp p.2.toRingHom) _
  · intro p
    apply (isIntegral_algebraMap_iff (R := ℤ) (A := L) (B := AA)).mp
    change IsIntegral ℤ (↑(B p) : AA)
    rw [hb]
    exact (hint _).map (p.2.restrictScalars ℤ)

#print axioms commonField
#print axioms conjugateTuple
end Buchi.S4.Window.NF
