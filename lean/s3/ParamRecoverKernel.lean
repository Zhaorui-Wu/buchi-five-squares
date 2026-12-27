import ParameterKernel
import MordellReturnWindow

/-! Recovering a pair of degree-B integer polynomials requires only
2(B+1) columns. The number of equations does not affect the estimate. -/

open Matrix Module Buchi.S4.Window
namespace Buchi.S3.Param

private theorem recover_cost {n b : ℕ} {l : ℝ} (hb : 8 ≤ b)
    (hl : 1 ≤ l) (hn : n ≤ 2*(b+1)) :
    ((n:ℝ)*Real.exp ((b:ℝ)^33*l))^n ≤ Real.exp ((b:ℝ)^35*l) := by
  have hn₂ : 2*n ≤ b^2 := by nlinarith
  have hr : (n:ℝ) ≤ Real.exp ((b:ℝ)^33*l) := by
    have h : n ≤ b^33 := (show n ≤ b^2 by omega).trans (Nat.pow_le_pow_right (by omega) (by decide))
    calc
      _ ≤ (b:ℝ)^33 := by exact_mod_cast h
      _ ≤ (b:ℝ)^33*l := le_mul_of_one_le_right (by positivity) hl
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc
    _ ≤ (Real.exp ((b:ℝ)^33*l) * Real.exp ((b:ℝ)^33*l))^n := by gcongr
    _ = Real.exp ((↑(2*n):ℝ) * ((b:ℝ)^33*l)) := by rw [Real.exp_nat_mul,pow_mul,sq]
    _ ≤ Real.exp ((b:ℝ)^2 * ((b:ℝ)^33*l)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn₂) (by positivity)
    _ = _ := by congr 1; ring

variable {ι κ : Type*} {l : ℝ}

/-- Integral Cramer vector for a rectangular system, with no row bound. -/
theorem recoverKernel_of_card [Fintype κ] {b : ℕ}
    (A : Matrix ι κ ℤ) (hb : 8 ≤ b) (hl : 1 ≤ l) (hn : Fintype.card κ ≤ 2*(b+1))
    (hA : ∀ i j, |(A i j:ℝ)| ≤ Real.exp ((b:ℝ)^33*l))
    (hx : ∃ x : κ → ℚ, x ≠ 0 ∧ A.map (Int.castRingHom ℚ) *ᵥ x = 0) :
    ∃ y : κ → ℤ, y ≠ 0 ∧ A.map (Int.castRingHom ℚ) *ᵥ (fun j => (y j:ℚ)) = 0 ∧
      ∀ j, |(y j:ℝ)| ≤ Real.exp ((b:ℝ)^35*l) := by
  obtain ⟨x,hx,he⟩ := hx
  let K := LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin
  have hd : 0 < finrank ℚ K :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x,he⟩,fun h => hx (congrArg Subtype.val h)⟩
  obtain ⟨G,hG,hi,hs⟩ := parameterKernel (r := finrank ℚ K) A _
    (Real.one_le_exp (by positivity)) hA rfl
  let i : Fin (finrank ℚ K) := ⟨0,hd⟩
  have hg : (fun j => (G i j:ℚ)) ∈ K := by
    change (fun j => (G i j:ℚ)) ∈ LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin
    rw [← hs]
    exact Submodule.subset_span (Set.mem_range_self i)
  refine ⟨G i,?_,hg,fun j => (hG i j).trans (recover_cost hb hl hn)⟩
  intro h
  apply hi.ne_zero i
  funext p
  simp [h]

/-- Specialization to the numerator and denominator columns of §3. -/
theorem recoverKernel (A : Matrix ι (Bool × Fin (B+1)) ℤ) (hl : 1 ≤ l)
    (hA : ∀ i j, |(A i j:ℝ)| ≤ Real.exp ((B:ℝ)^33*l))
    (hx : ∃ x : Bool × Fin (B+1) → ℚ, x ≠ 0 ∧ A.map (Int.castRingHom ℚ) *ᵥ x = 0) :
    ∃ y : Bool × Fin (B+1) → ℤ, y ≠ 0 ∧
      A.map (Int.castRingHom ℚ) *ᵥ (fun j => (y j:ℚ)) = 0 ∧
      ∀ j, |(y j:ℝ)| ≤ Real.exp ((B:ℝ)^35*l) :=
  recoverKernel_of_card A (by decide : 8 ≤ B) hl
    (by rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]) hA hx

#print axioms recoverKernel
end Buchi.S3.Param
