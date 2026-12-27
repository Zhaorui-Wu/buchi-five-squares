import FirstTriProjection
import TriAffine
import FirstMinor

open Arithmetic.WittCoordinateVanishing.Buchi06
open Buchi.S6.Lattice
open Polynomial

namespace Buchi.S6
noncomputable section
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "Tag" => (Σ _ : XY →₀ ℕ, ℕ)
local notation "E" => chartEval k p (planeWitt k p 0)

theorem tri_first_zero (hp : 4 < p) (i j : Fin 5) (hij : i ≠ j) (a b : XY →₀ ℕ)
    (ha : blank a) (hb : blank b) (u v r : ℕ) (q : k[X])
    (hlt : @LT.lt Tag (triOrder p).toLT ⟨b,v⟩ ⟨a,u⟩) :
    (E (pairS k p i j) (blockPoly k a u q)).coeff (fill b v r) = 0 := by
  refine tri_zero k p _ _ (tri_good_first k p hp i j hij) rfl a b ha hb u v r q ?_ hlt
  rw [chart_eval_X]
  exact first_base_support k p i j q

theorem tri_first_diag (hp : 4 < p) (i j : Fin 5) (hij : i ≠ j) (a : XY →₀ ℕ)
    (ha : blank a) (u r : ℕ) (q : k[X])
    (he : (E (pairS k p i j) (blockPoly k a u q)).coeff (fill a u r) = 0) :
    (taylor (centre k i j) q).coeff r = 0 := by
  apply first_base_taylor k p hp i j hij q r
  have hw : Finsupp.weight (fun _ : XY => (0 : ℕ)) a = 0 := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  have ht := tri_diag k p _ _ (tri_good_first k p hp i j hij) rfl a ha u r q
  rw [hw, add_zero, chart_eval_X] at ht
  exact ht (first_base_support k p i j q) he

/-- The actual doubly-low two-mark rows admit the Taylor minor for all
five stages, including the empty stage at mark zero. -/
theorem first_rows (hp : 4 < p) (i : Fin 5) : FirstRows k p i :=
  first_rows_of_tri k p i (tri_first_zero k p hp i) (tri_first_diag k p hp i)

#print axioms first_rows

end
end Buchi.S6
