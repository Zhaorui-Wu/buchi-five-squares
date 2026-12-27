import Labelled

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S11
noncomputable section

variable {ι : Type}

/-- The two last divisors each occupy a single position.  We retain all
ten first-stage positions and put ones in every unused later position. -/
def paperRows (rowsA : Fin 10 → MvPolynomial ι ℤ) (t x y : ι) (negative : Bool)
    (j : ℕ) (a : Fin 10) : MvPolynomial ι ℤ :=
  match j with
  | 0 => rowsA a
  | 1 => if a = 0 then MvPolynomial.X t else 1
  | 2 => if a = 0 then
           if negative then -(MvPolynomial.X x * MvPolynomial.X y)
           else MvPolynomial.X x * MvPolynomial.X y
         else 1
  | _ => 1

def paperPowers (b j : ℕ) (a : Fin 10) : ℕ :=
  match j with
  | 0 => b
  | 1 => if a = 0 then g₀ else 0
  | 2 => if a = 0 then lastK else 0
  | _ => 0

variable (p : ℕ) (K : Type) [Field K] [CharP K p]

def baseMap : MvPolynomial ι ℤ →+* idealMvPowerSeries K (fun _ : ι => 22) :=
  (grpOver p (fun _ : ι => 22) K).toRingHom.comp
    (MvPolynomial.map (Int.castRingHom K))

def baseLabel (i : ι) := baseMap p K (MvPolynomial.X i)

variable (rowsA : Fin 10 → MvPolynomial ι ℤ) (t x y : ι) (negative : Bool) (b : ℕ)

theorem labelledRows_eq (j : ℕ) (a : Fin 10) :
    labelledRows p K (paperRows rowsA t x y negative) (paperPowers b) j a = baseMap p K (paperRows rowsA t x y negative j a) ^ paperPowers b j a := rfl

theorem step_two_rows (a : Fin 10) :
    labelledRows p K (paperRows rowsA t x y negative) (paperPowers b) 1 a = 1 ∨ labelledRows p K (paperRows rowsA t x y negative) (paperPowers b) 1 a = (baseLabel p K t)^g₀ ∨ labelledRows p K (paperRows rowsA t x y negative) (paperPowers b) 1 a = -((baseLabel p K t)^g₀) := by
  by_cases ha : a = 0
  · right; left
    rw [labelledRows_eq]
    simp only [paperRows, paperPowers, ha, ite_true, baseLabel]
  · left
    simp only [labelledRows, paperPowers, ha, ite_false, pow_zero]

private theorem signed_pow {A : Type} [CommRing A] (z : A) (n : ℕ) :
    (-z)^n = z^n ∨ (-z)^n = -(z^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    rcases ih with h|h
    · exact Or.inr (by rw [h,mul_neg])
    · exact Or.inl (by rw [h,neg_mul_neg])

theorem step_three_rows (a : Fin 10) :
    let M := (baseLabel p K x * baseLabel p K y)^lastK
    labelledRows p K (paperRows rowsA t x y negative) (paperPowers b) 2 a = 1 ∨ labelledRows p K (paperRows rowsA t x y negative) (paperPowers b) 2 a = M ∨ labelledRows p K (paperRows rowsA t x y negative) (paperPowers b) 2 a = -M := by
  dsimp only
  by_cases ha : a = 0
  · right
    rw [labelledRows_eq]
    cases negative
    · left; simp only [paperRows,paperPowers,ha,ite_true,Bool.false_eq_true,ite_false,map_mul,baseLabel]
    · simp only [paperRows,paperPowers,ha,ite_true,map_neg,map_mul,baseLabel]
      exact signed_pow _ _
  · left
    simp only [labelledRows, paperPowers, ha, ite_false, pow_zero]

#print axioms step_three_rows
end
end Buchi.S11
