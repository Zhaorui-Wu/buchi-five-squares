import Mathlib

namespace Buchi.S3.Param

theorem relationBudget {B d e : ℕ} {l : ℝ} (hB : 8 ≤ B) (hd : d ≤ B^5)
    (he : 19 ≤ e) (hl : 1 ≤ l) :
    Real.exp (2*(B:ℝ)^e*l) * ((Real.exp l)^d *
      (((B:ℝ)+1) * (((B:ℝ)+1) * (Real.exp l)^(B+1)))^d) ≤
      Real.exp ((B:ℝ)^(e+1)*l) := by
  have hcost : 2*B^e + d*(3*B+2) ≤ B^(e+1) := by
    have hsmall : d*(3*B+2) ≤ B^e := calc
      _ ≤ B^5 * B^2 := Nat.mul_le_mul hd (by nlinarith)
      _ = B^7 := (pow_add B 5 2).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    calc
      _ ≤ 3*B^e := by omega
      _ ≤ B*B^e := Nat.mul_le_mul_right _ (by omega)
      _ = _ := (pow_succ' B e).symm
  have h : (B:ℝ)+1 ≤ Real.exp ((B:ℝ)*l) :=
    (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr (by nlinarith))
  calc
    _ ≤ Real.exp (2*(B:ℝ)^e*l) * ((Real.exp l)^d *
        (Real.exp ((B:ℝ)*l) * (Real.exp ((B:ℝ)*l) * (Real.exp l)^(B+1)))^d) := by
      gcongr
    _ = Real.exp (((2*B^e + d*(3*B+2) : ℕ):ℝ) * l) := by
      simp only [← Real.exp_nat_mul,← Real.exp_add,Nat.cast_add,Nat.cast_mul,
        Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcost) (by positivity))

#print axioms relationBudget
end Buchi.S3.Param
