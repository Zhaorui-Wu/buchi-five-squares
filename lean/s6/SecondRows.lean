import PaperRanks
import ContactImage

open Module LinearMap
open Arithmetic.WittCoordinateVanishing.Buchi06
namespace Buchi.S6
noncomputable section
open Lattice

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "Poly" => MvPolynomial XY k
local notation "ℒ" => contactKernels p (lowTest k p)
local notation "𝒯" => contactKernels p (squareTest k p)

def squareRestricted (i : Fin 5) : contactSpace k p →ₗ[k] Poly :=
  (squareTest k p i).domRestrict (contactSpace k p)

def SecondRows (i : Fin 5) : Prop :=
  ∃ (lo : {j : Fin 5 // j ≠ i} → Poly →ₗ[k] Poly)
    (sq : {j : Fin 5 // j < i} → Poly →ₗ[k] Poly),
    (∀ j (f : contactSpace k p), lowTest k p j.val f = 0 → lo j (squareRestricted k p i f) = 0) ∧
    (∀ j (f : contactSpace k p), squareRestricted k p j.val f = 0 →
      sq j (squareRestricted k p i f) = 0) ∧
    TaylorMinor k ((offendingSpace p k).map (mixedRows i lo sq))
      i (secondCap p) (secondOrd p) (secondPrior p)

theorem SecondRows.bound (hp : 4 < p) (i : Fin 5) (h : SecondRows k p i) :
    stepCost (before (⨅ j, ℒ j) 𝒯 i) (𝒯 i) ≤ costCount p i := by
  obtain ⟨lo,sq,hl,hs,hr⟩ := h
  refine contact_rows ℒ (squareRestricted k p) i (offendingSpace p k) lo sq ?_
    (fun j f h => hl j f (LinearMap.mem_ker.mp h)) hs (cutCount p i) (costCount p i)
    (second_bound p hp _ i hr) (offending_rank p k i)
  intro f hf
  exact squareTest_mem k p i f.val f.property (LinearMap.mem_ker.mp (hf i))

#print axioms SecondRows.bound
end
end Buchi.S6
