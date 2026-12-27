import BranchMain
import SeedField
import SeedRestrict

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Window.NF Window.NF.RR NumberField Module Buchi.S3 MordellPlaneCurves.AbcStatement
local notation "PS" => PowerSeries AA
variable {E : IntermediateField ℚ AA} [NumberField E] {m : Mark AA D}
    {l : ℝ} {e : D →ₐ[AA] LaurentSeries AA} {r w : PS}

variable {K : IntermediateField ℚ AA} [NumberField K] {q : valuationSubringInProof AA D}
local notation "inc" => IntermediateField.inclusion


omit [submoduleInProof_4 AA D] in
theorem descend_section {n : ℕ} (j : K ≤ E) {N : Fin n → Polynomial E}
    (hN : NumeratorData N l) (hl : 1 ≤ l)
    (hs : ∀ z : E, absoluteLogHeight z ≤ (B:ℝ)^75*l → (z:AA) ∈ K)
    (A : ℤ) (p : Fin n → Polynomial ℤ) (v u : D) :
    ∃ M : Fin n → Polynomial K, NumeratorData M l ∧
      sectionValue A p v u M = sectionValue A p v u N := by
  have mem (i t) : (((N i).coeff t):AA) ∈ K := by
    by_cases ht : t ≤ 4*B^2+8
    · exact hs _ ((hN.2 i t ht).trans (growHeight (by decide) hl))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hN.1 i).trans_lt (not_le.mp ht))]
      exact_mod_cast K.zero_mem
  obtain ⟨M,hM,he⟩ := hN.restrict j mem
  refine ⟨M,hM,?_⟩
  rw [← extend_section j A p u v M,show (fun i => (M i).map (inc j).toRingHom) = N from funext he]

#print axioms descend_section
end
end Buchi.S4
