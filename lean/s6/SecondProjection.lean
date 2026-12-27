import SecondGood
import SecondBase
import SecondKill
import TriAffine
import FirstTriProjection
import SquareColsMinor

open Arithmetic.WittCoordinateVanishing.Buchi06
open WittVector Polynomial Buchi.S6.Lattice
namespace Buchi.S6
noncomputable section
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "V" => (planeWitt k p 1)

omit [CharP k p] in
private theorem second_v0 (i j : Fin 5) (z : WittVector p (MvPolynomial XY k)) :
    secondChange k p i j z (MvPolynomial.X v0) = (secondS k p i j z).coeff 0 := by
  rw [secondChange,chart_eval_X]
  rfl

theorem secondLo_good (hp : 4 < p) (i j : Fin 5) (hij : i ≠ j) :
    TriGood p (secondChange k p i j V) (fun _ => 0) := by
  apply tri_good_affine k p hp i j hij (planeWitt k p 0 ^ 2)
  rw [map_pow]
  exact (tri_plane k p).pow_const 2

theorem secondLo_diag (hp : 4 < p) (i j : Fin 5) (hj : j ≠ i)
    (a : XY →₀ ℕ) (ha : blank a) (u : ℕ) (q : k[X]) (m : ℕ)
    (he : (secondChange k p i j V (blockPoly k a u q)).coeff (fill a u m) = 0) :
    (taylor (centre k i j) q).coeff m = 0 := by
  have hs := second_base_support k p 1 i j q
  rw [pow_one] at hs
  apply second_base_taylor k p 1 (by decide) hp i j hj.symm q m
  rw [one_mul,pow_one,← second_v0]
  refine tri_diag k p _ _ (secondLo_good k p hp i j hj.symm) rfl a ha u m q ?_ ?_
  · rw [second_v0]
    exact hs
  · simpa [Finsupp.weight_apply] using he

theorem secondLo_off (hp : 4 < p) (i j : Fin 5) (hj : j ≠ i)
    (a a' : XY →₀ ℕ) (ha : blank a) (ha' : blank a') (u u' : ℕ)
    (hlt : @LT.lt _ (triOrder p).toLT ⟨a,u⟩ ⟨a',u'⟩) (q : k[X]) (m : ℕ) :
    (secondChange k p i j V (blockPoly k a' u' q)).coeff (fill a u m) = 0 := by
  have hs := second_base_support k p 1 i j q
  rw [pow_one] at hs
  refine tri_zero k p _ _ (secondLo_good k p hp i j hj.symm) rfl a' a ha' ha u' u m q ?_ hlt
  rw [second_v0]
  exact hs

theorem secondSq_diag (hp : 4 < p) (i j : Fin 5) (hj : j ≠ i)
    (a : XY →₀ ℕ) (ha : blank a) (u : ℕ) (q : k[X]) (m : ℕ)
    (he : (secondChange k p i j (V^2) (blockPoly k a u q)).coeff
      (fill a u (2*m + Finsupp.weight (yWeight p) a)) = 0) :
    (taylor (centre k i j) q).coeff m = 0 := by
  apply second_base_taylor k p 2 (by decide) hp i j hj.symm q m
  rw [← second_v0]
  refine tri_diag k p _ _ (secondSq_good k p hp i j hj.symm) rfl a ha u (2*m) q ?_ he
  rw [second_v0]
  exact second_base_support k p 2 i j q

theorem secondSq_off (hp : 4 < p) (i j : Fin 5) (hj : j ≠ i)
    (a a' : XY →₀ ℕ) (ha : blank a) (ha' : blank a') (u u' : ℕ)
    (hlt : @LT.lt _ (triOrder p).toLT ⟨a,u⟩ ⟨a',u'⟩) (q : k[X]) (m : ℕ) :
    (secondChange k p i j (V^2) (blockPoly k a' u' q)).coeff
      (fill a u (2*m + Finsupp.weight (yWeight p) a)) = 0 := by
  refine tri_zero k p _ _ (secondSq_good k p hp i j hj.symm) rfl a' a ha' ha u' u _ q ?_ hlt
  rw [second_v0]
  exact second_base_support k p 2 i j q

theorem secondRows_actual (hp : 4 < p) (i : Fin 5) : SecondRows k p i :=
  secondRows_of_minor k p hp i
    (squareMinor k p i (secondLo_diag k p hp i) (secondLo_off k p hp i)
      (secondSq_diag k p hp i) (secondSq_off k p hp i))

#print axioms secondRows_actual
end
end Buchi.S6
