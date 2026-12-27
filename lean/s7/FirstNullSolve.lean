import FirstNullScaledContact
import MarkRows

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial WittVector Buchi.S11
open scoped Ring
namespace Buchi.S7
noncomputable section

structure MarkData (ι κ : Type) where
  i : Fin 5
  g : ι
  h : ι
  lam : κ
  theta : κ

variable {ι κ : Type}

def MarkData.Valid (d : MarkData ι κ) (ρ : κ → MvPolynomial ι ℤ) (x y : ι)
    (r : Fin 5 → ι) : Prop :=
  d.g ≠ d.h ∧ ρ d.lam = X (r d.i) - X d.g * X d.h ∧
    ρ d.theta = sqRelation x y r d.i

theorem mark_difference_unit (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]
    (hp : 21 < p) (i j : Fin 5) (hij : i ≠ j) :
    IsUnit ((j.val : TruncatedWittVector p 22 R) - i.val) := by
  let W := TruncatedWittVector p 22 R
  have h (a b : Fin 5) (hab : a < b) : IsUnit ((b.val : W) - a.val) := by
    rw [← Nat.cast_sub (show a.val ≤ b.val by omega)]
    apply isUnit_of_dvd_unit _ (factorial_unit22 p R hp 4 (by decide))
    exact map_dvd (Nat.castRingHom W) (Nat.dvd_factorial
      (show 0 < b.val-a.val by omega) (show b.val-a.val ≤ 4 by omega))
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h i j hlt
  · simpa only [neg_sub] using (h j i hgt).neg

section
variable {R : Type} [CommRing R] (i j : Fin 5) (a b : R)

def slope : R :=
  ((j.val : R) - i.val)⁻¹ʳ * ((b - (j.val : R)^2) - (a - (i.val : R)^2))

def intercept : R := a - (i.val : R)^2 - i.val * slope i j a b

theorem solve_marks (h : IsUnit ((j.val : R) - i.val)) :
    flowMark (intercept i j a b) (slope i j a b) i = a ∧
    flowMark (intercept i j a b) (slope i j a b) j = b := by
  have he : ((j.val : R)-i.val) * slope i j a b =
      (b - (j.val : R)^2) - (a - (i.val : R)^2) :=
    Ring.mul_inverse_cancel_left _ _ h
  unfold flowMark intercept
  constructor
  · ring
  · linear_combination he

theorem recover_marks (h : IsUnit ((j.val : R) - i.val))
    (T S T' S' : R) (hi : flowMark T S i = flowMark T' S' i)
    (hj : flowMark T S j = flowMark T' S' j) : T = T' ∧ S = S' := by
  unfold flowMark at hi hj
  have hs : S = S' := by
    apply h.mul_right_cancel
    linear_combination hj - hi
  rw [hs] at hi
  exact ⟨add_right_cancel (add_right_cancel hi),hs⟩
end

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
local notation "A" => idealMvPowerSeries K (fun _ : ι => 22)
local notation "E" => elimInr (fun _ : κ => 22)
local notation "B" => MvPolynomial E A
local notation "W" => TruncatedWittVector p 22 B

def originalWitt (x : ι) : TruncatedWittVector p 22 A :=
  truncate 22 (aevalIdentity p (fun _ : ι => 22) K x)

def rawLabel (κ : Type) (x : ι) : TruncatedWittVector p 22
    (MvPolynomial (elimInr (fun _ : κ => 22)) A) :=
  flowMap p C (originalWitt p K x)

def rawError (ι : Type) (a : κ) : TruncatedWittVector p 22
    (MvPolynomial E (idealMvPowerSeries K (fun _ : ι => 22))) :=
  truncate 22 (aevalIdentity p (fun _ : κ => 22) _ a)

def solvedRoot (d : MarkData ι κ) : W :=
  rawLabel p K κ d.g * rawLabel p K κ d.h + rawError p K ι d.lam

variable (r : Fin 5 → ι) (d e : MarkData ι κ)

/-- Leave every root except the two at the selected marks independent. -/
def solvedY (i : Fin 5) : W :=
  if i = d.i then solvedRoot p K d else
  if i = e.i then solvedRoot p K e else rawLabel p K κ (r i)

def solvedValue (m : MarkData ι κ) : W :=
  solvedY p K r d e m.i ^ 2 + rawError p K ι m.theta

def solvedS : W := slope d.i e.i (solvedValue p K r d e d) (solvedValue p K r d e e)

def solvedT : W := intercept d.i e.i (solvedValue p K r d e d) (solvedValue p K r d e e)

variable [CharP K p]

theorem solved_values (hp : 21 < p) (hij : d.i ≠ e.i) :
    flowMark (solvedT p K r d e) (solvedS p K r d e) d.i = solvedValue p K r d e d ∧
    flowMark (solvedT p K r d e) (solvedS p K r d e) e.i = solvedValue p K r d e e :=
  solve_marks _ _ _ _ (mark_difference_unit p B hp d.i e.i hij)

#print axioms solved_values
end
end Buchi.S7
