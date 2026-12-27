import ParameterKernel

/-! Budget for kernel bases with at most (B+1)² unknowns. -/
namespace Buchi.S3.Param
open Matrix Submodule Module

variable {ι κ : Type*} [Fintype κ] {r B e : ℕ} {l : ℝ}

private lemma kernel_cost {n : ℕ} (hB : 8 ≤ B) (he : 3 ≤ e)
    (hl : 1 ≤ l) (hn : n ≤ (B+1)^2) :
    ((n:ℝ)*Real.exp ((B:ℝ)^e*l))^n ≤ Real.exp ((B:ℝ)^(e+3)*l) := by
  have hn₂ : 2*n ≤ B^3 := by
    calc
      _ ≤ 2*(2*B)^2 := Nat.mul_le_mul_left _ (hn.trans (Nat.pow_le_pow_left (by omega) _))
      _ = 8*B^2 := by ring
      _ ≤ B*B^2 := Nat.mul_le_mul_right _ hB
      _ = B^3 := by ring
  have hn' : (n:ℝ) ≤ Real.exp ((B:ℝ)^e*l) := by
    have h : n ≤ B^e := (show n ≤ B^3 by omega).trans (Nat.pow_le_pow_right (by omega) he)
    calc
      _ ≤ (B:ℝ)^e := by exact_mod_cast h
      _ ≤ (B:ℝ)^e*l := le_mul_of_one_le_right (by positivity) hl
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc
    _ ≤ (Real.exp ((B:ℝ)^e*l) * Real.exp ((B:ℝ)^e*l))^n := by gcongr
    _ = Real.exp ((↑(2*n):ℝ) * ((B:ℝ)^e*l)) := by rw [Real.exp_nat_mul, pow_mul, pow_two]
    _ ≤ Real.exp ((B:ℝ)^3 * ((B:ℝ)^e*l)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn₂) (by positivity)
    _ = _ := by rw [pow_add]; congr 1; ring

/-- Applicable to the product relations (e=20) and the operator equations (e=24). -/
theorem parameterKernel_cost (A : Matrix ι κ ℤ) (hB : 8 ≤ B) (he : 3 ≤ e)
    (hl : 1 ≤ l) (hn : Fintype.card κ ≤ (B+1)^2)
    (hA : ∀ i j, |(A i j:ℝ)| ≤ Real.exp ((B:ℝ)^e*l))
    (hr : finrank ℚ (LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin) = r) :
    ∃ G : Fin r → κ → ℤ, (∀ i j, |(G i j:ℝ)| ≤ Real.exp ((B:ℝ)^(e+3)*l)) ∧
      LinearIndependent ℚ (fun i p => (G i p:ℚ)) ∧
      span ℚ (Set.range (fun i p => (G i p:ℚ))) =
        LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin := by
  obtain ⟨G,hG,hi,hs⟩ := parameterKernel A _ (Real.one_le_exp (by positivity)) hA hr
  exact ⟨G, fun i j => (hG i j).trans (kernel_cost hB he hl hn), hi, hs⟩

theorem independent_integer_matrices {J n : Type*} [Fintype J] (G : J → n × n → ℤ)
    (hi : LinearIndependent ℚ (fun i p => (G i p:ℚ))) :
    LinearIndependent ℚ (fun i => (Matrix.of fun r s => G i (r,s)).map (Int.castRingHom ℚ)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp hi
  funext p
  have h := congrArg (fun A : Matrix n n ℚ => A p.1 p.2) hc
  simpa only [Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.of_apply, Matrix.zero_apply, Int.coe_castRingHom, Pi.zero_apply, Pi.smul_apply] using h

#print axioms parameterKernel_cost
#print axioms independent_integer_matrices
end Buchi.S3.Param
