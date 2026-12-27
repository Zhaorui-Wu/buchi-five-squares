import ParameterKernelRows
import ParameterKernelAdjugate

/-! A full basis of small integer solutions, independently of the number of equations. -/
namespace Buchi.S3.Param
open Matrix Submodule Module

variable {ι κ : Type*} [Fintype κ] {r : ℕ}

/-- Select integral vectors forming a basis of the rational kernel. The estimates
do not require a basis of the saturated lattice. -/
theorem parameterKernel (A : Matrix ι κ ℤ) (R : ℝ) (hR : 1 ≤ R)
    (hA : ∀ i j, |(A i j:ℝ)| ≤ R)
    (hr : finrank ℚ (LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin) = r) :
    ∃ G : Fin r → κ → ℤ, (∀ i j, |(G i j:ℝ)| ≤ ((Fintype.card κ:ℝ)*R)^Fintype.card κ) ∧
      LinearIndependent ℚ (fun i p => (G i p:ℚ)) ∧
      span ℚ (Set.range (fun i p => (G i p:ℚ))) =
        LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin := by
  classical
  obtain ⟨D,I,hD,hS,hV⟩ := parameterKernel_rows A R hR hA
  let V := LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin
  let S := D.map (Int.castRingHom ℚ)
  let g := fun j : {j // j ∉ I} => S.adjugate.col j.val
  obtain ⟨hi,hs⟩ := parameterKernel_adjugate S I hS V hV
  have hj : Fintype.card {j // j ∉ I} = r := by
    rw [← finrank_span_eq_card hi, hs]
    exact hr
  let e := (Fintype.equivFinOfCardEq hj).symm
  let G := fun i : Fin r => D.adjugate.col (e i).val
  have he : (fun i p => (G i p:ℚ)) = g ∘ e := by
    have hm : D.adjugate.map (Int.castRingHom ℚ) = S.adjugate :=
      (Int.castRingHom ℚ).map_adjugate D
    funext i p
    exact congrArg (fun Q : Matrix κ κ ℚ => Q p (e i).val) hm
  refine ⟨G, fun i j => parameterKernel_adjugate_le D R hR hD j (e i).val, ?_⟩
  rw [he, Set.range_comp, e.surjective.range_eq, Set.image_univ]
  exact ⟨hi.comp _ e.injective, hs⟩

#print axioms parameterKernel
end Buchi.S3.Param
