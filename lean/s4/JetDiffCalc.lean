import JetDiff
open Polynomial
namespace Buchi.S4.Window.NF.RR.JD
noncomputable section
variable {K : Type} [Field K]

def atBranch (y : PowerSeries K) : K[X][X] →+* PowerSeries K :=
  eval₂RingHom coeToPowerSeries.ringHom y

@[simp] theorem atBranch_X (y : PowerSeries K) :
    atBranch y X = y := eval₂_X _ _
@[simp] theorem atBranch_C (y : PowerSeries K) (a : K[X]) :
    atBranch y (C a) = (a : PowerSeries K) := eval₂_C _ _

theorem dx_monomial (i : ℕ) (a : K[X]) :
    dx (monomial i a) = monomial i a.derivative := by
  ext j : 1
  rw [coeff_dx,coeff_monomial,coeff_monomial]
  split <;> simp

theorem dx_add (A B : K[X][X]) : dx (A+B) = dx A + dx B := by
  ext i : 1
  simp

theorem chain (y : PowerSeries K) (G : K[X][X]) :
    PowerSeries.derivative (atBranch y G) = atBranch y (dx G) +
      atBranch y G.derivative * PowerSeries.derivative y := by
  induction G using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [dx_add, map_add, hf,hg]
    ring
  | monomial i a =>
    rw [dx_monomial, derivative_monomial]
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, atBranch_C,
      atBranch_X,
      Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
      PowerSeries.derivative_coe]
    have hi : ((i : K[X]) : PowerSeries K) = (i : PowerSeries K) :=
      map_natCast coeToPowerSeries.ringHom i
    rw [hi]
    ring

theorem flow_chain {y : PowerSeries K} {F : K[X][X]} (hy : atBranch y F = 0)
    (G : K[X][X]) :
    atBranch y (flow F G) = atBranch y F.derivative * PowerSeries.derivative (atBranch y G) := by
  have hd := chain y F
  rw [hy,map_zero] at hd
  rw [flow,map_sub,map_mul,map_mul,chain]
  linear_combination atBranch y G.derivative * hd

theorem U_chain {y : PowerSeries K} {F : K[X][X]} (hy : atBranch y F = 0)
    (k : ℕ) :
    atBranch y (U F k) = atBranch y F.derivative ^ (2*k) * PowerSeries.derivative^[k] y := by
  induction k with
  | zero => simp [U]
  | succ k ih =>
    rw [U,map_sub,map_mul,flow_chain hy,map_mul,map_mul,map_natCast,flow_chain hy,
        ih,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,
        smul_eq_mul,nsmul_eq_mul,Function.iterate_succ_apply',Nat.mul_succ,pow_add]
    cases he : 2*k with
    | zero => simp; ring
    | succ n => rw [Nat.add_sub_cancel,pow_succ]; ring

theorem V_chain [CharZero K] {y : PowerSeries K} {F : K[X][X]} (hy : atBranch y F = 0)
    (k : ℕ) :
    ∃ z : PowerSeries K, atBranch y (V F k) * z = atBranch y (U F k) ∧
      PowerSeries.constantCoeff z = PowerSeries.coeff k y := by
  have hk : (k.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  refine ⟨PowerSeries.C ((k.factorial : K)⁻¹) * PowerSeries.derivative^[k] y, ?_, ?_⟩
  · rw [U_chain hy,V,map_mul,map_natCast,map_pow]
    rw [← map_natCast (PowerSeries.C : K →+* PowerSeries K),mul_mul_mul_comm,
      ← map_mul,mul_inv_cancel₀ hk,map_one,one_mul]
  rw [map_mul,PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_iterate_derivative,
      inv_mul_cancel_left₀ hk]

#print axioms U_chain
#print axioms V_chain
end
end Buchi.S4.Window.NF.RR.JD
