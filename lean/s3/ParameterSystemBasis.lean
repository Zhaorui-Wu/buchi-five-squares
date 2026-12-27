import ParameterSystemBound
import ParameterConj
import ParameterKernelCost

open Matrix Module
namespace Buchi.S3
noncomputable section

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Two rounds of integral Cramer generators: relations of the product
table first, then equations for compatible endomorphisms. -/
theorem parameterSystem_basis (M : Matrix m (n × n) ℤ)
    {B : ℕ} {l : ℝ} (hB : 8 ≤ B) (hl : 1 ≤ l) (hn : Fintype.card n ≤ B+1)
    (hM : ∀ r p, |(M r p:ℝ)| ≤ Real.exp ((B:ℝ)^20*l))
    (hd : finrank ℚ (parameterConjSpace (M.map (Int.castRingHom ℚ))) = 3) :
    ∃ G : Fin 3 → Matrix n n ℤ,
      (∀ i r s, |(G i r s:ℝ)| ≤ Real.exp ((B:ℝ)^27*l)) ∧
      LinearIndependent ℚ (fun i => (G i).map (Int.castRingHom ℚ)) ∧
      Submodule.span ℚ (Set.range fun i => (G i).map (Int.castRingHom ℚ)) =
        parameterConjSpace (M.map (Int.castRingHom ℚ)) := by
  have hcols : Fintype.card (n × n) ≤ (B+1)^2 := by
    rw [Fintype.card_prod,sq]
    exact Nat.mul_le_mul hn hn
  obtain ⟨V,hV,_,hs⟩ := Param.parameterKernel_cost (e := 20) M hB (by decide) hl hcols hM rfl
  have hA := parameterSystem_cost M V hB hl hn hM hV
  have hd' := parameterSystem_finrank M V hs hd
  obtain ⟨G,hG,hlin,hg⟩ := Param.parameterKernel_cost (e := 24)
    (parameterSystem M V) hB (by decide) hl hcols hA hd'
  exact ⟨fun i => Matrix.of fun r s => G i (r,s),fun i r s => hG i (r,s),
    Param.independent_integer_matrices G hlin,parameterSystem_span M V hs G hg⟩

/-- The complete concrete input for traceSpaceCost. No bound on the
entries of either change-of-basis matrix appears in the conclusion. -/
theorem parameterSystem_data {a : ℕ} (M : Matrix m (n × n) ℤ)
    (P : Matrix (Fin (a+1)) n ℚ) (Q : Matrix n (Fin (a+1)) ℚ)
    {B : ℕ} {l : ℝ} (hB : 8 ≤ B) (hl : 1 ≤ l) (hn : Fintype.card n ≤ B+1)
    (hM : ∀ r p, |(M r p:ℝ)| ≤ Real.exp ((B:ℝ)^20*l))
    (ha : 0 < a) (hp : P * Q = 1) (hq : Q * P = 1)
    (htab : ConjTable (M.map (Int.castRingHom ℚ)) P) :
    ∃ G : Fin 3 → Matrix n n ℤ,
      (∀ i r s, |(G i r s:ℝ)| ≤ Real.exp ((B:ℝ)^27*l)) ∧
      Submodule.span ℚ (Set.range fun i => (G i).map (Int.castRingHom ℚ)) =
        parameterConjSpace (M.map (Int.castRingHom ℚ)) ∧
      finrank ℚ (parameterConjSpace (M.map (Int.castRingHom ℚ))) = 3 ∧
      ∃ A ∈ parameterConjSpace (M.map (Int.castRingHom ℚ)), A ≠ 0 ∧ (A^2).trace = 0 := by
  obtain ⟨hd,hex⟩ := parameterConj_dimension _ P Q ha hp hq htab
  obtain ⟨G,hG,_,hs⟩ := parameterSystem_basis M hB hl hn hM hd
  exact ⟨G,hG,hs,hd,hex⟩

#print axioms parameterSystem_basis
#print axioms parameterSystem_data
end
end Buchi.S3
