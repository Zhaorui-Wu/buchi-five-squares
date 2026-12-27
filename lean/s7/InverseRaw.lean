import InverseGap
import InverseForward
import FlowLinear
import PlaneMarks

open Polynomial Buchi.S9
namespace Buchi.S7
noncomputable section

variable {S : Type} [CommRing S] {p : ℕ} {σ : S →+* S[X]}
    {φ : Slot → MvPolynomial Slot S} {x y : S} {Y : Fin 5 → S}

def flowDiagonal (p : ℕ) (x y : S) (Y : Fin 5 → S) (i : Slot) : S :=
  if i.1 then (if i.2.val = 0 then flowW x y 0 else flowB Y) ^ rawWt p i
  else -(flowW x y 1 ^ rawWt p i)

private theorem power_complement {v u pi0 : S} (hu : u * v = pi0)
    (du : (σ u).natDegree ≤ 10) (r : ℕ) :
    ∃ z : S, z * v^r = pi0^r ∧ (σ z).natDegree ≤ 10 * r := by
  refine ⟨u^r,by rw [← mul_pow,hu],?_⟩
  rw [map_pow,mul_comm]
  exact natDegree_pow_le_of_le _ du

/-- Explicit diagonal complements in the base mark and root factors.
Only the degrees of x, y and the five base roots are required. -/
theorem flow_complement (hx : (σ x).natDegree ≤ 1) (hy : (σ y).natDegree ≤ 1)
    (hY : ∀ j, (σ (Y j)).natDegree ≤ 1) (i : Slot) :
    ∃ z : S, z * flowDiagonal p x y Y i = (markProd x y * ∏ j, Y j) ^ rawWt p i ∧
      (σ z).natDegree ≤ 10 * rawWt p i := by
  have dm := mark_degree σ x y 1 hx hy
  have dY : (σ (∏ j, Y j)).natDegree ≤ 5 := by
    simpa using degree_product σ Finset.univ Y 1 hY
  have dM : (σ (markProd x y)).natDegree ≤ 5 := by
    simpa [markProd] using degree_product σ Finset.univ (mark x y) 1 dm
  have hw (j : Fin 5) : ∃ z : S, z * flowW x y j ^ rawWt p i =
      (markProd x y * ∏ l, Y l) ^ rawWt p i ∧ (σ z).natDegree ≤ 10 * rawWt p i := by
    refine power_complement (u := mark x y j * ∏ l, Y l) ?_ ?_ _
    · rw [mul_right_comm]
      congr 1
      exact Finset.mul_prod_erase _ (mark x y) (Finset.mem_univ j)
    · rw [map_mul]
      exact natDegree_mul_le.trans ((Nat.add_le_add (dm j) dY).trans (by decide))
  rw [flowDiagonal]
  split
  · split
    · exact hw 0
    · refine power_complement (u := markProd x y * Y 0) ?_ ?_ _
      · rw [mul_assoc]
        exact congrArg (markProd x y * ·) (Finset.mul_prod_erase _ Y (Finset.mem_univ 0))
      · rw [map_mul]
        exact natDegree_mul_le.trans ((Nat.add_le_add dM (hY 0)).trans (by decide))
  · obtain ⟨z,hz,dz⟩ := hw 1
    exact ⟨-z, by rw [neg_mul_neg,hz], by simpa using dz⟩

/-- Only the ordinary raw support, forward coefficient degrees and the
linear diagonal remain as slot-map inputs to the triangular theorem. -/
theorem forward_of_raw (hx : (σ x).natDegree ≤ 1) (hy : (σ y).natDegree ≤ 1)
    (hY : ∀ j, (σ (Y j)).natDegree ≤ 1)
    (hd : ∀ i, (φ i).coeff (unitSlot i) = flowDiagonal p x y Y i)
    (hr : ∀ i, ∀ a ∈ (φ i).support, a ≠ unitSlot i → RawSlot p i a)
    (hdeg : ∀ i, ∀ a ∈ (φ i).support, a ≠ unitSlot i →
      (σ ((φ i).coeff a)).natDegree ≤ 1000 * rawWt p i) :
    Forward p σ (markProd x y * ∏ j, Y j) φ := by
  constructor
  · intro i
    rw [hd]
    exact flow_complement hx hy hY i
  · intro i a ha he
    have hw := hr i a ha he
    exact ⟨hw.charge_le, hw.gap, hdeg i a ha he⟩

#print axioms forward_of_raw
end
end Buchi.S7
