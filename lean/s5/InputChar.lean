import InputValues
import InputCoeff

open Buchi.S11 Buchi.S11.Source06
namespace Buchi.S5.Input

theorem equations_char {Y : Roots} {h : ℝ} (m : Witness Y h)
    (hh : (Numeric.F primeK : ℝ) ≤ h) (hp : 0 < h) (i : Eqn) :
    CharZeroCondition primeK (Numeric.F primeK) (16 * (M₁ : ℝ) * h) (equations m.shift i) := by
  rcases i with i | i | e | j
  · exact InputCoeff.shiftEq hh hp x t m.shift m.bound
  · exact InputCoeff.sq hh hp x y root i
  · exact InputCoeff.prodEq hh hp (root (endpoint e)) (part e false) (part e true)
  · exact InputCoeff.momentEq hh hp (coord j false) u y t (coord j true) j.val
      (Nat.le_of_lt_succ j.isLt)

theorem rows_char {h : ℝ} (negative : Bool)
    (hh : (Numeric.F primeK : ℝ) ≤ h) (hp : 0 < h) (j : ℕ) (hj : j < 3) (f : Fin 10) :
    CharZeroCondition primeK (Numeric.F primeK) (16 * (M₁ : ℝ) * h)
      (paperRows pairs t x y negative j f) := by
  interval_cases j
  · exact InputCoeff.prod hh hp (part (f,false) false) (part (f,true) false)
  · rw [paperRows]
    split
    · exact InputCoeff.var hh hp t
    · exact InputCoeff.one hh hp
  · rw [paperRows]
    split
    · split
      · exact InputCoeff.negProd hh hp x y
      · exact InputCoeff.prod hh hp x y
    · exact InputCoeff.one hh hp

#print axioms equations_char
#print axioms rows_char
end Buchi.S5.Input
