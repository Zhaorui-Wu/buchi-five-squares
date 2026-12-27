import PrimitiveWindow
import PrimitiveTraceBudget
import PlaceVector
open Module AlgebraicFunctionFields.V IntermediateField
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4.Window
noncomputable section
local notation "K" => AlgebraicNumbers

variable {Ω E I J : Type} [Field Ω] [Algebra K Ω] [submoduleInProof_4 K Ω]
  [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]

theorem evalTrace (b : Basis I ℚ E) (u : J → (E →ₐ[ℚ] K) → Ω)
    (Q : valuationSubringInProof K Ω) (h : ∀ j τ, Q.1 (u j τ) ≤ 1) (p : J × I) :
    Q.ev (weightedTrace b id u p) =
      ∑ τ : E →ₐ[ℚ] K, τ (b p.2) * Q.ev (u p.1 τ) := by
  let f : MvPolynomial (E →ₐ[ℚ] K) K :=
    ∑ τ, MvPolynomial.C (τ (b p.2)) * MvPolynomial.X τ
  simpa [weightedTrace, Algebra.smul_def, f] using
    (Q.mvPolynomialIdentity_35 (u p.1) (h p.1) f).2

def SourceRows (x : Ω) (s : J → Ω) (b : Basis I ℚ E) (l : ℝ) : Prop :=
  let n := finrank K⟮x⟯ Ω
  ∀ P : Fin (n^2+1) → valuationSubringInProof K Ω, Function.Injective P →
    (∀ i, (natDegreeBound K x)⁻ (P i) = 0 ∧ (P i).ev x = (i.val:K)) →
    NF.CommonVectorHeights (fun (p : J × I × (E →ₐ[ℚ] K)) i =>
        p.2.2 (b p.2.1) * (P i).ev (s p.1)) ((B:ℝ)^84 * l)

theorem sourceBudget [Fintype J] [Fintype I] {x : Ω} (s : J → Ω) (b : Basis I ℚ E)
    (ρ : J → (E →ₐ[ℚ] K) → J)
    (hp : ∀ j, s j ∈ pImpl (natDegreeBound K x)⁻)
    {l : ℝ} (hl : 1 ≤ l) (hg : Real.log (finrank ℚ E : ℝ) ≤ (B:ℝ)^4)
    (hb : SourceRows x s b l) :
    FamilyRows x (weightedTrace b id (fun j τ => s (ρ j τ))) l := by
  intro P hP hr
  have hs (i) : ∀ j, (P i).1 (s j) ≤ 1 := sampleRegular hp (P i) (hr i).1
  simp_rw [evalTrace b (fun j τ => s (ρ j τ)) _ (fun j τ => hs _ (ρ j τ))]
  have h := NF.synchronized (hb P hP hr)
  rw [← AlgHom.card ℚ E K] at hg
  exact traceBudget _ hl hg (h.reindex (fun p : (J × I) × (E →ₐ[ℚ] K) =>
    (ρ p.1.1 p.2, p.1.2, p.2)))

#print axioms sourceBudget
end
end Buchi.S4.Window
