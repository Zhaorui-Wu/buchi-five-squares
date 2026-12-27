import ProjectDet
import WindowMass
import MordellReturn

open Polynomial MvPolynomial
namespace Buchi.S2.Singular
noncomputable section

local notation "R" => MvPolynomial (Fin 2) ℤ
local notation "T" => MvPolynomial (Fin 1) ℤ

theorem source_mass (F : R) (B : ℕ) (L : ℝ) (hd : F.totalDegree ≤ B)
    (hl : 1 + S4.coeffLogSup F ≤ L) :
    1 ≤ L ∧ coeffMass F ≤ ((B:ℝ)+1)^2 * Real.exp (L-1) := by
  let c := max (F.support.sup fun m => (F.coeff m).natAbs) 1
  have hc : 1 ≤ (c:ℝ) := by exact_mod_cast (le_max_right _ (1:ℕ))
  change 1 + Real.log c ≤ L at hl
  have he : (c:ℝ) ≤ Real.exp (L-1) :=
    (Real.log_le_iff_le_exp (zero_lt_one.trans_le hc)).mp (by linarith only [hl])
  refine ⟨by linarith only [hl, Real.log_nonneg hc],?_⟩
  apply le_trans (b := ∑ _ ∈ F.support, Real.exp (L-1))
  · apply Finset.sum_le_sum
    intro d hd'
    have hx : (F.coeff d).natAbs ≤ c := (Finset.le_sup
      (f := fun m => (F.coeff m).natAbs) hd').trans (le_max_left _ _)
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact (Nat.cast_le.mpr hx).trans he
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast window_card F B hd)
      (Real.exp_pos _).le

theorem entry (F : R) (B : ℕ) (hd : F.totalDegree ≤ B) (i : ℕ) :
    let a := (finSuccEquiv ℤ 1 F).coeff i
    a.totalDegree ≤ B ∧ coeffMass a ≤ coeffMass F := by
  constructor
  · by_cases hi : (finSuccEquiv ℤ 1 F).coeff i = 0
    · simp [hi]
    exact ((Nat.le_add_right _ i).trans
      (totalDegree_coeff_finSuccEquiv_add_le F i hi)).trans hd
  · let s := ((finSuccEquiv ℤ 1 F).coeff i).support
    refine le_trans ?_ (coeffMass_on F (s.image (Finsupp.cons i)))
    rw [Finset.sum_image]
    · simp only [coeffMass,finSuccEquiv_coeff_coeff,s,le_refl]
    · exact fun _ _ _ _ he => (Finsupp.cons_injective2 he).2

theorem deriv_entry (f : T[X]) (B : ℕ) (H : ℝ) (hd : f.natDegree ≤ B)
    (hH : 0 ≤ H) (he : ∀ i, (f.coeff i).totalDegree ≤ B ∧ coeffMass (f.coeff i) ≤ H)
    (i : ℕ) :
    (f.derivative.coeff i).totalDegree ≤ B ∧
    coeffMass (f.derivative.coeff i) ≤ B * H := by
  rw [coeff_derivative]
  by_cases hi : i+1 ≤ B
  · have hx : (i:T)+1 = MvPolynomial.C ((i:ℤ)+1) := by simp
    rw [hx]
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C,add_zero]
      exact (he _).1
    · refine (coeffMass_mul _ _).trans ?_
      rw [MvPolynomial.C_apply,coeffMass_monomial,Int.cast_add,Int.cast_one,Int.cast_natCast,
        abs_of_nonneg (by positivity),mul_comm (B:ℝ)]
      exact mul_le_mul (he _).2 (by exact_mod_cast hi) (by positivity) hH
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (not_le.mp hi)),zero_mul]
    simp [coeffMass,mul_nonneg (Nat.cast_nonneg B) hH]

theorem resultant_bounds (f : T[X]) (B : ℕ) (H : ℝ) (hB : 0 < B)
    (hd : f.natDegree ≤ B) (hH : 0 ≤ H)
    (he : ∀ i, (f.coeff i).totalDegree ≤ B ∧ coeffMass (f.coeff i) ≤ H) :
    let n := f.natDegree + f.derivative.natDegree
    (f.resultant f.derivative).totalDegree ≤ n*B ∧
    coeffMass (f.resultant f.derivative) ≤ (n.factorial:ℝ) * (B * H)^n := by
  let a := f.natDegree
  let b := f.derivative.natDegree
  let N := Polynomial.sylvester f f.derivative a b
  have hle : H ≤ B*H := le_mul_of_one_le_left hH (by exact_mod_cast (show 1 ≤ B from hB))
  have hz := hH.trans hle
  have hh (i j : Fin (a+b)) : (N i j).totalDegree ≤ B ∧ coeffMass (N i j) ≤ B * H := by
    unfold N Polynomial.sylvester
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · rw [Matrix.of_apply,Fin.addCases_left]
      split
      · exact deriv_entry f B H hd hH he _
      · simp [coeffMass,hz]
    · rw [Matrix.of_apply,Fin.addCases_right]
      split
      · exact ⟨(he _).1,(he _).2.trans hle⟩
      · simp [coeffMass,hz]
  have h := project_det_cols N (fun _ => B) (fun _ => B * H) hh
  simp only [Finset.sum_const,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id] at h
  exact h

#print axioms resultant_bounds
end
end Buchi.S2.Singular
