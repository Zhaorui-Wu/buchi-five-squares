import ParamPoleMember
import WindowMassBasic

open Buchi.S3 IntermediateField AlgebraicFunctionFields.V Module
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open Buchi.S4.Window Buchi.S4.Window.NF Buchi.S4.Window.NF.RR
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D} {l : ℝ} {m : ℕ}
  {E : IntermediateField ℚ AA}
  {K I : Type} [Field K] [Algebra E K] [Fintype I]
  {q : valuationSubringInProof AA D}
open scoped Classical

open Buchi.S2 MvPolynomial
namespace Window.NF.RR
variable {n : ℕ} {A : ℤ}

theorem polePoly_degree (hn : n ≤ B) (A : ℤ) (W : Col n → ℤ) :
    (polePoly A W).totalDegree ≤ B^3 := by
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul ..).trans (le_trans
    (add_le_add ((totalDegree_mul ..).trans (add_le_add le_rfl (totalDegree_pow ..)))
    ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (totalDegree_mul ..)))) ?_)
  rw [totalDegree_C,totalDegree_C,totalDegree_X,totalDegree_X,zero_add,zero_add,mul_one,mul_one]
  exact (Nat.add_le_add (Nat.le_of_lt_succ i.2.isLt) (i.1.isLt.le.trans hn)).trans
    (by decide +kernel)

private theorem cardinal_exp (hn : n ≤ B) (hl : 1 ≤ l) :
    Fintype.card (Col n) ≤ Real.exp ((B:ℝ)^4*l) := by
  have hm : Fintype.card (Col n) ≤ B^4 := by
    rw [show Fintype.card (Col n) = n*(4*B^2+8+1) by simp only [Fintype.card_prod,Fintype.card_fin]]
    exact (Nat.mul_le_mul_right _ hn).trans (by decide +kernel)
  have hh : (Fintype.card (Col n) : ℝ) ≤ (B:ℝ)^4 := by exact_mod_cast hm
  exact hh.trans ((le_mul_of_one_le_right (by positivity) hl).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

theorem polePoly_mass (hn : n ≤ B) (hl : 1 ≤ l) (hA : |(A:ℝ)| ≤ Real.exp l)
    (W : Col n → ℤ) {e : ℕ} (he : 18 ≤ e) (hW : ∀ i, |(W i:ℝ)| ≤ Real.exp ((B:ℝ)^e*l)) :
    coeffMass (polePoly A W) ≤ Real.exp ((B:ℝ)^(e+1)*l) := by
  have hC (x : ℤ) : coeffMass (MvPolynomial.C x : Plane) = |(x:ℝ)| := coeffMass_monomial (0 : (Fin 2) →₀ ℕ) x
  have hX (i : Fin 2) : coeffMass (X i : Plane) = 1 := by
    rw [X,coeffMass_monomial,Int.cast_one,abs_one]
  have hY : coeffMass (MvPolynomial.C A * X 0 : Plane) ≤ Real.exp l := by
    refine (coeffMass_mul ..).trans ?_
    rw [hX,hC,mul_one]
    exact hA
  refine (coeffMass_sum ..).trans (le_trans
    (Finset.sum_le_card_nsmul _ _ (Real.exp ((B:ℝ)^e*l) * Real.exp ((B:ℝ)*l)) ?_) ?_)
  · intro i _
    refine (coeffMass_mul ..).trans (mul_le_mul ((coeffMass_mul ..).trans ?_) ?_
      (coeffMass_nonneg _) (Real.exp_pos _).le)
    · refine (mul_le_mul_of_nonneg_left (coeffMass_pow ..) (coeffMass_nonneg _)).trans ?_
      rw [hX,hC,one_pow,mul_one]
      exact hW _
    · refine (coeffMass_pow ..).trans ((pow_le_pow_left₀ (coeffMass_nonneg _) hY _).trans ?_)
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.1.isLt.le.trans hn) (by positivity)
  · rw [nsmul_eq_mul,Finset.card_univ]
    refine (mul_le_mul_of_nonneg_right (cardinal_exp hn hl) (by positivity)).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,← add_mul,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hb : 3 ≤ (B:ℝ) := by exact_mod_cast (show 3 ≤ B by decide)
    have h₁ := pow_le_pow_right₀ (show 1 ≤ (B:ℝ) by linarith) (show 4 ≤ e by omega)
    have h₂ : (B:ℝ) ≤ (B:ℝ)^4 := by exact_mod_cast (show B ≤ B^4 by decide +kernel)
    rw [pow_succ]
    exact (show (B:ℝ)^4 + ((B:ℝ)^e + (B:ℝ)) ≤ (B:ℝ)^e*3 by linarith).trans
      (mul_le_mul_of_nonneg_left hb (by positivity))

#print axioms polePoly_mass
end Window.NF.RR
end
end Buchi.S4
