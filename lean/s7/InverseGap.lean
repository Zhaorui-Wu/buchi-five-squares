import InverseNormalize

open Buchi.S9
namespace Buchi.S7
noncomputable section

def etaWt (p : ℕ) (j : Slot) : ℕ := if j.1 then 0 else rawWt p j
def etaRaw (p : ℕ) : Index →+ ℕ := Finsupp.weight (etaWt p)

/-- Raw conditions on a non-diagonal monomial of a forward increment.
The only low-cost top-level mixing is η entering the second vector. -/
structure RawSlot (p : ℕ) (i : Slot) (a : Index) : Prop where
  order : rawWt p i ≤ raw p a
  first : i.1 = false → rawWt p i ≤ etaRaw p a
  level : ∀ j ∈ a.support, j.2.val ≤ i.2.val
  shape : (∀ j ∈ a.support, j.2.val < i.2.val) ∨
    2 * rawWt p i ≤ raw p a ∨ (i.1 = true ∧ a = unitSlot (false,i.2))

private theorem eta_charge (p : ℕ) (a : Index) : 3 * etaRaw p a ≤ charge p a := by
  rw [etaRaw, charge, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [smul_eq_mul, smul_eq_mul, mul_left_comm]
  apply Nat.mul_le_mul_left
  cases hj : j.1 <;> simp [etaWt,cost,rawWt,hj]

private theorem base_charge (p : ℕ) (a : Index) (h : ∀ j ∈ a.support, j.2.val ≤ 0) :
    3 * raw p a ≤ charge p a := by
  rw [raw, charge, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [smul_eq_mul, smul_eq_mul, mul_left_comm]
  apply Nat.mul_le_mul_left
  simp [cost,rawWt,Nat.eq_zero_of_le_zero (h j hj)]

private theorem q_lower (p : ℕ) (a : Index) (d : ℕ)
    (h : ∀ j ∈ a.support, d + j.2.val ≤ 22) :
    d * raw p a + etaRaw p a ≤ q p a := by
  rw [raw, etaRaw, q, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum, Finsupp.sum, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm, ← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hd := h j hj
  cases he : j.1
  · simp only [aux, etaWt, he, Bool.false_eq_true, ↓reduceIte, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · simp only [aux, etaWt, he, ↓reduceIte, add_zero]
    exact Nat.mul_le_mul_right _ (by omega)

variable {p : ℕ} {i : Slot} {a : Index}

theorem RawSlot.charge_le (h : RawSlot p i a) : charge p (unitSlot i) ≤ charge p a := by
  have e : charge p (unitSlot i) = cost p i.1 i.2.val := by
    simp [charge,unitSlot,Finsupp.weight_single]
  rw [e]
  cases hi : i.1
  · exact (Nat.mul_le_mul_left 3 (h.first hi)).trans (eta_charge p a)
  · by_cases hz : i.2.val = 0
    · have hm := h.level
      rw [hz] at hm
      simpa [cost,hz,rawWt] using
        (Nat.mul_le_mul_left 3 h.order).trans (base_charge p a hm)
    · rw [cost, ite_eq_left ⟨rfl,hz⟩,charge_eq]
      exact h.order.trans (raw_le p a)

theorem RawSlot.gap (h : RawSlot p i a) : aux p i + rawWt p i ≤ q p a := by
  have hi : i.2.val ≤ 21 := Nat.le_of_lt_succ i.2.isLt
  let d := 22 - i.2.val
  have hd : 1 ≤ d := by unfold d; omega
  have hb : 23 - i.2.val = d + 1 := by unfold d; omega
  have hu : aux p i ≤ d * rawWt p i + etaRaw p a := by
    cases he : i.1
    · simp only [aux,he,Bool.false_eq_true,↓reduceIte,hb,Nat.succ_mul]
      exact Nat.add_le_add_left (h.first he) _
    · simp only [aux,he,↓reduceIte]
      exact Nat.le_add_right _ _
  rcases h.shape with hl|hw|⟨he,ha⟩
  · have hq := q_lower p a (d+1) (by
      intro j hj
      have := hl j hj
      unfold d
      omega)
    apply le_trans _ hq
    have hd' := Nat.mul_le_mul_left (d+1) h.order
    rw [Nat.succ_mul, Nat.succ_mul] at hd'
    rw [Nat.succ_mul]
    omega
  · have hq := q_lower p a d (by
      intro j hj
      have := h.level j hj
      unfold d
      omega)
    have hd' := Nat.mul_le_mul_left d hw
    rw [two_mul, mul_add] at hd'
    have hl : rawWt p i ≤ d * rawWt p i := Nat.le_mul_of_pos_left _ hd
    omega
  · rw [ha, q_unit]
    simp [aux,he,rawWt,hb,d,Nat.succ_mul]

#print axioms RawSlot.gap
#print axioms RawSlot.charge_le
end
end Buchi.S7
