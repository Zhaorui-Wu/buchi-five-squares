import ContactBound
import ShiftDegree
import LocalShiftCoeff
import WittLocalDegree
import ContactOrder

open MvPolynomial Buchi.S9
namespace Buchi.S10
variable {k L Q F : Type} [Field k] [Field L] [IsAlgClosed L] [Fintype Q] [Fintype F]
variable (p : ℕ) [Fact p.Prime]
local notation "P" => p^21

theorem count_lifts (ρ : Slots k 21 →+* L) (f : MvPolynomial (Increments 21) k)
    (hr : ∀ u ∈ f.support, Finsupp.weight (rawWt p) u ≤ 2*A*P)
    (he : ∀ u ∈ f.support, 1000*27*Finsupp.weight (secondEnergy p) u ≤ 824*43*A*P)
    (rows : F → PairSlots k 21) (hrows : ∀ j, rows j ∈ rawFamily p f (42*BuchiS8.delta₀*P))
    (hproj : ((fun v : Fin 22 → L => v 0) ''
      zeroLocus L (Ideal.span (Set.range (fun j => specializeS ρ (rows j))))).Finite)
    (v : Q → Fin 22 → L) (ha : Function.Injective (fun q => v q 0))
    (h : ∀ q, ∀ i : Increments 21 →₀ ℕ, wt p i ≤ 3*(a-reserve9-100)*P →
      eval (v q) (specializeS ρ ((pairShift k 21 p f).coeff i)) = 0) :
    Fintype.card Q ≤ 3002700430423764826139892154305384059 := by
  have hp := (Fact.out : p.Prime).pos
  refine contact_bound p hp (fun j => specializeS ρ (rows j)) ?_
    (fun q => shiftLocal p (v q)) (fun q => shiftLocal_symm_bound p (v q)) ?_
    (fun q => v q 0) ha (fun q => shiftLocal_center p (v q)) hproj
  · intro j
    obtain ⟨i,_,hi⟩ := hrows j
    rw [← hi]
    exact contact_degree p ρ f hr he i
  · intro q j
    exact contact_order p f ((eval (v q)).comp (specializeS ρ)) (specializeS ρ)
      (shiftLocal p (v q)) (local_shift_coeff p ρ (v q)) (h q) _ (hrows j)

#print axioms count_lifts
end Buchi.S10
