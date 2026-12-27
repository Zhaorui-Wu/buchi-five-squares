import SingularBudgetReal
import SingularBudgetDet
import SingularRes

open Polynomial MvPolynomial
namespace Buchi.S2
noncomputable section

local notation "R" => MvPolynomial (Fin 2) ℤ
local notation "T" => MvPolynomial (Fin 1) ℤ
local notation "φ" => MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)

private theorem singular_move (F : R) :
    let f := finSuccEquiv ℤ 1 F
    singularRes F = φ (f.resultant f.derivative) := by
  dsimp only
  rw [singularRes,singularF_map,derivative_map,natDegree_map_eq_of_injective (φ).injective,
    natDegree_map_eq_of_injective (φ).injective,resultant_map_map]
  rfl

private theorem unique_degree_bound (P : T) : (φ P).natDegree ≤ P.totalDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_uniqueAlgEquiv]
  apply MvPolynomial.notMem_support_iff.mp
  intro hm
  have hx := le_totalDegree hm
  rw [Finsupp.sum_single_index (by rfl)] at hx
  exact hi.not_ge hx

private theorem unique_mass_bound (P : T) :
    ∑ i ∈ (φ P).support, |((φ P).coeff i : ℝ)| ≤ coeffMass P := by
  refine le_trans ?_ (coeffMass_on P ((φ P).support.image (Finsupp.single default)))
  rw [Finset.sum_image]
  · simp only [coeff_uniqueAlgEquiv,le_refl]
  · intro i _ j _ h
    simpa using DFunLike.congr_fun h default

/-- The Sylvester matrix has at most 2B-1 columns. Thus the bound
includes B=1 and the empty resultant when f is constant in x. -/
theorem singular_budget_sum (F : R) (B : ℕ) (L : ℝ) (hB : 0 < B)
    (hd : F.totalDegree ≤ B) (hl : 1 + S4.coeffLogSup F ≤ L) :
    (singularRes F).natDegree ≤ 2*B^2 ∧
    ∑ i ∈ (singularRes F).support, |((singularRes F).coeff i:ℝ)| ≤
      Real.exp ((B:ℝ)^8 * (L+1)) := by
  let f := finSuccEquiv ℤ 1 F
  have hf : f.natDegree ≤ B := by
    rw [show f.natDegree = _ from natDegree_finSuccEquiv F]
    exact (degreeOf_le_totalDegree ..).trans hd
  have hn : f.natDegree + f.derivative.natDegree + 1 ≤ 2*B := by
    have := natDegree_derivative_le f
    omega
  obtain ⟨hL,hM⟩ := Singular.source_mass F B L hd hl
  obtain ⟨hdeg,hmass⟩ := Singular.resultant_bounds f B _ hB hf
    ((coeffMass_nonneg _).trans hM)
    (fun i => ⟨(Singular.entry F B hd i).1,(Singular.entry F B hd i).2.trans hM⟩)
  rw [singular_move]
  refine ⟨(unique_degree_bound _).trans (hdeg.trans ?_),
    (unique_mass_bound _).trans (hmass.trans (Singular.det_budget B _ L hB hn hL))⟩
  rw [sq,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem singular_budget (F : R) (B : ℕ) (L : ℝ) (hB : 0 < B)
    (hd : F.totalDegree ≤ B) (hl : 1 + S4.coeffLogSup F ≤ L) :
    (singularRes F).natDegree ≤ 2*B^2 ∧
    ∀ i, |((singularRes F).coeff i:ℝ)| ≤ Real.exp ((B:ℝ)^8 * (L+1)) := by
  obtain ⟨h₁,h₂⟩ := singular_budget_sum F B L hB hd hl
  refine ⟨h₁,fun i => ?_⟩
  by_cases hi : i ∈ (singularRes F).support
  · exact (Finset.single_le_sum (fun j _ => abs_nonneg (((singularRes F).coeff j):ℝ))
      hi).trans h₂
  · rw [Polynomial.notMem_support_iff.mp hi,Int.cast_zero,abs_zero]
    exact (Real.exp_pos _).le

#print axioms singular_budget_sum
#print axioms singular_budget
end
end Buchi.S2
