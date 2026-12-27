import Homogenize06

open Buchi.Witt MvPolynomial WittVector
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace Arithmetic.WittCoordinateVanishing.Buchi06
noncomputable section

variable {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CommRing S]

/-- u is only the inverse of the base coefficient, not a Witt inverse. -/
def reciprocal22 (z : WittVector p S) (u : S) : WittVector p S :=
  numer z (teichmuller p (z.coeff 0)) 21 * teichmuller p u ^ 22

theorem reciprocal22_cancel [CharP S p] (z : WittVector p S) (u : S)
    (hu : z.coeff 0 * u = 1) :
    truncate 22 (z * reciprocal22 z u) = 1 := by
  unfold reciprocal22
  rw [← mul_assoc, map_mul, denom z 21, ← map_mul]
  change truncate 22 (teichmuller p (z.coeff 0) ^ 22 * teichmuller p u ^ 22) = 1
  rw [← mul_pow, ← map_mul, hu, map_one, one_pow, map_one]

def displacement (z : WittVector p S) (x : Pt p (Fin 2) S)
    (U : Pt p (Fin 3) S) (u : S) : Pt p (Fin 2) S :=
  fun i => reciprocal22 (z + U 2) u * (U i.castSucc - U 2 * x i)

theorem chart_translate [CharP S p] (z : WittVector p S) (x : Pt p (Fin 2) S)
    (U : Pt p (Fin 3) S) (u : S) (hu : (z + U 2).coeff 0 * u = 1) (i : Fin 3) :
    truncate 22 ((chart z x + U) i) =
      truncate 22 (chart (z + U 2) (x + displacement z x U u) i) := by
  by_cases h : i.val = 2
  · rw [show i = 2 from Fin.ext h, Pi.add_apply, chart_last, chart_last]
  let j : Fin 2 := ⟨i.val, by omega⟩
  have e : i = j.castSucc := Fin.ext rfl
  rw [e, Pi.add_apply, chart_first, chart_first, Pi.add_apply]
  unfold displacement
  rw [mul_add, ← mul_assoc, map_add _ _ (_ * _ * _), map_mul _ (_ * reciprocal22 _ _),
    reciprocal22_cancel _ _ hu, one_mul, ← map_add]
  congr 1
  ring

variable [Algebra K S]

/-- §8.2 evaluated on any commutative characteristic-p K-algebra. The
    identity only needs a unit in the zeroth slot and no Witt division. -/
theorem shifted_input [CharP S p] (z : WittVector p S) (x : Pt p (Fin 2) S)
    (U : Pt p (Fin 3) S) (u : S) (hu : (z + U 2).coeff 0 * u = 1)
    (N : ℕ) (f : MvPolynomial XY K) (hf : ExpCardCondition (clearing p) f N) :
    ev K (depInProof 3 22) (chart z x + U) (homInput p N f) =
      (z + U 2).coeff 0 ^ N *
        ev K (depInProof 2 22) (x + displacement z x U u) f := by
  rw [evalIdentity_5 (dep := depInProof 3 22) (chart_translate z x U u hu),
    eval_input _ _ _ _ hf]

/-- Exact finite identity between the two AAC derivative expansions. -/
theorem shifted_derivatives [CharP S p] (z : WittVector p S) (x : Pt p (Fin 2) S)
    (U : Pt p (Fin 3) S) (u : S) (hu : (z + U 2).coeff 0 * u = 1)
    (N : ℕ) (f : MvPolynomial XY K) (hf : ExpCardCondition (clearing p) f N) :
    let F := homInput p N f
    (∑ J ∈ (isRelPrimeBind p (depInProof 3 22) K F).support,
      ev K (depInProof 3 22) (chart z x) (D p K J F) *
      ev K (depInProof 3 22) U (monomial J 1)) =
    (z + U 2).coeff 0 ^ N *
      ∑ I ∈ (isRelPrimeBind p (depInProof 2 22) K f).support,
        ev K (depInProof 2 22) x (D p K I f) *
        ev K (depInProof 2 22) (displacement z x U u) (monomial I 1) := by
  intro F
  rw [← aevalIdentity_10 _ _ F (Finset.Subset.refl _),
      ← aevalIdentity_10 _ _ f (Finset.Subset.refl _)]
  exact shifted_input z x U u hu N f hf

#print axioms shifted_input
#print axioms shifted_derivatives
end
end Arithmetic.WittCoordinateVanishing.Buchi06
