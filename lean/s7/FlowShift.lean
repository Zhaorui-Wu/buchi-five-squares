import FlowWitt

open WittVector
namespace Buchi.S7
noncomputable section

variable {R : Type} [CommRing R]

def flowW (T S : R) (j : Fin 5) := ∏ i ∈ Finset.univ.erase j, flowMark T S i

def shiftT (T S η : R) := T - flowW T S 1 * η

def shiftS (T S η lam : R) := S + flowW T S 1 * η + flowW T S 0 * lam

/-- The η-increment vanishes at mark 1, the λ-increment at mark 0.
    All other marks occur explicitly in their respective products. -/
theorem mark_shift_dvd (T S η lam : R) (i : Fin 5) :
    flowMark T S i ∣ flowMark (shiftT T S η) (shiftS T S η lam) i := by
  have h (j : Fin 5) (hne : i ≠ j) : flowMark T S i ∣ flowW T S j :=
    Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ i⟩)
  rw [show flowMark (shiftT T S η) (shiftS T S η lam) i =
      flowMark T S i + ((i.val : R)-1)*(flowW T S 1*η) +
        (i.val : R)*(flowW T S 0*lam) by unfold shiftT shiftS flowMark; ring]
  refine dvd_add (dvd_add (dvd_refl _) ?_) ?_
  · by_cases hi : i = 1
    · simp [hi]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (h _ hi) _) _
  · by_cases hi : i = 0
    · simp [hi]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (h _ hi) _) _

variable {p : ℕ} [Fact p.Prime] [CharP R p]
    (T S : WittVector p R) (Y : Fin 5 → WittVector p R) (ξ η : WittVector p R) (l : R)
local notation "S★" => wittFlow T S Y ξ (some none)
local notation "T₀" => truncate 22 T
local notation "η₀" => truncate 22 η
local notation "L₀" => truncate 22 (teichmuller p l)

/-- The final increment is applied *after* the derivative flow. -/
theorem wittFlow_shift_dvd (hp : 21 < p) (hξ : ξ.coeff 0 = 0) (i : Fin 5) :
    wittFlow T S Y ξ (some (some i)) ^ 2 + truncate 22 (flowMark T S i - Y i ^ 2) ∣
      flowMark (shiftT T₀ S★ η₀) (shiftS T₀ S★ η₀ L₀) i := by
  rw [← wittFlow_squares hp T S Y ξ hξ i]
  exact mark_shift_dvd _ _ _ _ _

theorem wittFlow_contact (hp : 21 < p) (hξ : ξ.coeff 0 = 0) (i : Fin 5)
    (h : wittFlow T S Y ξ (some (some i)) ^ 2 ∣
      truncate 22 (flowMark T S i - Y i ^ 2)) :
    wittFlow T S Y ξ (some (some i)) ^ 2 ∣
      flowMark (shiftT T₀ S★ η₀) (shiftS T₀ S★ η₀ L₀) i :=
  dvd_trans (dvd_add (dvd_refl _) h) (wittFlow_shift_dvd T S Y ξ η l hp hξ i)

#print axioms mark_shift_dvd
#print axioms wittFlow_shift_dvd
#print axioms wittFlow_contact
end
end Buchi.S7
