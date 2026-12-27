import ParamColumnBound

open MvPolynomial
namespace Buchi.S3.Param

variable {E : Type*} [Field E] {B : ℕ}
local notation "Poly" => MvPolynomial (Fin 2) ℤ

/-- Each evaluated integer column carries the same denominator-clearing
factor, including the two endpoint powers. -/
theorem recoverColumn_eval (R S : Poly) (g : Fin 2 → E) (k : Fin 2)
    (i : Bool × Fin (B+1)) (hS : aeval g S ≠ 0) :
    aeval g (recoverColumn R S k i) =
      ((if i.1 then g k else 1) * (aeval g R / aeval g S)^i.2.val) * aeval g S ^ B := by
  have hf : aeval g (if i.1 then X k else (1:Poly)) = if i.1 then g k else 1 := by
    split <;> simp
  have hi : i.2.val ≤ B := Nat.le_of_lt_succ i.2.isLt
  have hp : (aeval g R / aeval g S)^i.2.val * aeval g S ^ B =
      aeval g R ^ i.2.val * aeval g S ^ (B-i.2.val) := by
    rw [div_pow]
    conv_lhs =>
      rhs
      rw [← Nat.add_sub_of_le hi,pow_add]
    rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hS)]
  rw [recoverColumn,map_mul,map_mul,map_pow,map_pow,hf,mul_assoc,mul_assoc,hp]

/-- Rational linear relations are exactly preserved by clearing S(g)^B. -/
theorem recoverColumn_eval_iff [Algebra ℚ E] (R S : Poly) (g : Fin 2 → E) (k : Fin 2)
    (c : Bool × Fin (B+1) → ℚ) (hS : aeval g S ≠ 0) :
    (∑ i, c i • aeval g (recoverColumn R S k i)) = 0 ↔
    (∑ i, c i • ((if i.1 then g k else 1) * (aeval g R / aeval g S)^i.2.val)) = 0 := by
  simp_rw [recoverColumn_eval R S g k _ hS,← smul_mul_assoc]
  rw [← Finset.sum_mul,mul_eq_zero,or_iff_left (pow_ne_zero B hS)]

#print axioms recoverColumn_eval_iff
end Buchi.S3.Param
