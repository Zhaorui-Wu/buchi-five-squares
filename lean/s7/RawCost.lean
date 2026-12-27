import HeightGap
import ActualCost
import ContactMarks
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Buchi.S11 Buchi.S6
namespace Buchi.S7
noncomputable section

variable {ι : Type} (p : ℕ) [Fact p.Prime] (x : ι) (q : ι → ℕ) (w : ι → ℝ)
local notation "D" => ProjectiveVarietiesCondition (fun _ : ι => 22)
local notation "A₇" => BuchiS8.A
local notation "a₇" => Buchi.S10.a
local notation "b₇" => divisorOrder

def slotMass (t : ι → ℕ) (u : D) : ℕ :=
  Finsupp.weight (fun v => t v.1.1 * p^v.1.2) u

omit [Fact p.Prime] in
theorem slotMass_eq (u : D) (hp : 0 < p) :
    asIdealEqP p (fun i => (q i:ℝ)) u * (p:ℝ)^21 = (slotMass p q u:ℝ) := by
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [slotMass, asIdealEqP, natDegreeBound, Finsupp.weight_apply, Finsupp.sum,
    nsmul_eq_mul, Finset.sum_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ (p:ℝ) 21, pow_succ]
  field_simp
  norm_cast
  ring

omit [Fact p.Prime] in
theorem weight_charge (t : ι → ℕ) (r : ℝ) (u : D)
    (hw : ∀ i, w i + 2*(1-r)*(t i:ℝ) ≤ q i) :
    asIdealEqP p w u + 2*(1-r)*asIdealEqP p (fun i => (t i:ℝ)) u ≤
      asIdealEqP p (fun i => (q i:ℝ)) u := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (2 * (1-r)), ← mul_add, ← mul_assoc (2*(1-r)), ← add_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right (hw _)
  unfold natDegreeBound
  positivity

theorem monomial_cap (t : ι → ℕ) (r W h : ℝ) (hr : r ≤ 1)
    (hw : 4 + r - 12/h ≤ W) (hl : 12*(b₇:ℝ)/h ≤ 1)
    (ht : ∀ i, w i + 2*(1-r)*(t i:ℝ) ≤ q i) (u : D)
    (hq : slotMass p q u ≤ (4*A₇+6*a₇)*p^21) (hu : lowOrder p ≤ slotMass p t u) :
    asIdealEqP p w u + 479 ≤ (b₇:ℝ)*W - 1 := by
  have hp := (Fact.out : p.Prime).pos
  have hp' : 0 < (p:ℝ)^21 := pow_pos (by exact_mod_cast hp) _
  have hq' : asIdealEqP p (fun i => (q i:ℝ)) u ≤ 4*(A₇:ℝ)+6*(a₇:ℝ) := by
    rw [← mul_le_mul_iff_left₀ hp',slotMass_eq p q u hp]
    exact_mod_cast hq
  have hu' : 10.83 / 27 * (A₇:ℝ) ≤ asIdealEqP p (fun i => (t i:ℝ)) u := by
    rw [← mul_le_mul_iff_left₀ hp',slotMass_eq p t u hp]
    unfold lowOrder at hu
    have hz : 1083*A₇*p^21 ≤ 2700*slotMass p t u := by omega
    have he : 1083*(A₇:ℝ)*(p:ℝ)^21 ≤ 2700*(slotMass p t u:ℝ) := by exact_mod_cast hz
    linarith only [he]
  have hs := mul_le_mul_of_nonneg_left hu' (mul_nonneg (by norm_num) (sub_nonneg.mpr hr) :
    0 ≤ 2*(1-r))
  linarith only [weight_charge p q w t r u ht,hs,hq',height_gap r W h hr hw hl]

#print axioms monomial_cap

end
end Buchi.S7
