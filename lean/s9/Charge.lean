import WittScale
open Polynomial
namespace Buchi.S9
noncomputable section

variable {S : Type} [CommRing S] (p : ℕ) [Fact p.Prime]

/-- false = first vector T, true = second vector S. -/
def cost (p : ℕ) (b : Bool) (i : ℕ) : ℕ :=
  if b = true ∧ i ≠ 0 then p^i else 3*p^i

def dilate (b : Bool) (u : WittVector p S) : WittVector p S[X] :=
  WittVector.mk p (fun i => X^(cost p b i) * C (u.coeff i))

theorem dilate_factor (b : Bool) (u : WittVector p S) :
    ∃ a : WittVector p S[X], dilate p b u =
      Buchi.Witt.scaleSlots p (X^(if b then 1 else 3)) a := by
  let r := if b then 1 else 3
  refine ⟨WittVector.mk p (fun i => X^(cost p b i - r*p^i) * C (u.coeff i)), ?_⟩
  ext i
  have hh : r*p^i ≤ cost p b i := by
    cases b <;> simp [r, cost] <;> split <;> omega
  dsimp only [r] at hh ⊢
  simp only [dilate, WittVector.coeff_mk, Buchi.Witt.scaleSlots, ← pow_mul,
    ← mul_assoc, ← pow_add, Nat.add_sub_of_le hh]

theorem add_cost (b : Bool) (u v : WittVector p S) (i : ℕ) :
    X^(cost p b i) ∣ (dilate p b u + dilate p b v).coeff i := by
  by_cases hi : i = 0
  · subst i
    rw [WittVector.add_coeff_zero]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
  obtain ⟨a,ha⟩ := dilate_factor p b u
  obtain ⟨c,hc⟩ := dilate_factor p b v
  rw [ha, hc, Buchi.Witt.scale_add]
  refine ⟨(a+c).coeff i, ?_⟩
  simp only [Buchi.Witt.scaleSlots, WittVector.coeff_mk, ← pow_mul]
  cases b <;> simp [cost, hi]

#print axioms add_cost
end
end Buchi.S9
