import SecondRows
import ContactPair

open Module LinearMap
open Arithmetic.WittCoordinateVanishing.Buchi06
open Buchi.S6.Lattice
namespace Buchi.S6
noncomputable section

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "Poly" => MvPolynomial XY k
local notation "ℒ" => contactKernels p (lowTest k p)

def doubleRows (i : Fin 5) (j : {j : Fin 5 // j < i}) : contactSpace k p →ₗ[k] Poly :=
  (pairLow k p i j.val).domRestrict (contactSpace k p)

def FirstRows (i : Fin 5) : Prop :=
  TaylorMinor k (LinearMap.range (LinearMap.pi (doubleRows k p i))) i
    (firstCap p) (fun _ => 0) (firstPrior p)

theorem FirstRows.bound (hp : 4 < p) (i : Fin 5) (h : FirstRows k p i) :
    savedCount p i ≤ codim (before ⊤ ℒ i ⊔ ℒ i) := by
  refine low_rows ℒ i (doubleRows k p i) ?_ ?_ (savedCount p i) (first_bound p hp _ i h)
  · intro j f hf
    exact pairLow_left k p hp i j.val (ne_of_gt j.property) f.val (mem_ker.mp hf)
  · intro j f hf
    exact pairLow_right k p hp i j.val (ne_of_gt j.property) f.val (mem_ker.mp hf)

#print axioms FirstRows.bound
end
end Buchi.S6
