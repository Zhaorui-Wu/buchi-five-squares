import FirstNullDegree
import WittScale

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial Buchi.S11 Buchi.S9
namespace Buchi.S7
noncomputable section
variable (p : ℕ) {K : Type} [Field K] {ι κ : Type}
local notation "S" => idealMvPowerSeries K (fun _ : ι => 22)
local notation "P" => p ^ 21
local notation "E" => elimInr (fun _ : κ => 22)

/-- Scale only the selected discrepancy labels, including all their slots. -/
def errorRate (sel : κ → Bool) (v : E) : ℕ :=
  if sel v.1.1 then p^v.1.2 else 0

def scaleErrors (sel : κ → Bool) (t : S) : MvPolynomial E S →+* MvPolynomial E S :=
  eval₂Hom C (fun v => C (t ^ errorRate p sel v) * X v)

variable [Fact p.Prime] in
theorem scaleErrors_witt (sel : κ → Bool) (t : S) (i : κ) :
    WittVector.map (scaleErrors p sel t) (aevalIdentity p (fun _ : κ => 22) S i) =
      WittVector.teichmuller p (C (if sel i then t else 1)) *
        aevalIdentity p (fun _ : κ => 22) S i := by
  rw [← Buchi.Witt.scale_eq]
  ext j
  simp only [WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk,
    Buchi.Witt.scaleSlots]
  split
  · erw [scaleErrors, eval₂Hom_X']
    cases h : sel i <;> simp [errorRate,h]
  · simp

variable [Fact p.Prime] [CharP K p] in
theorem restoreErrors_witt (ρ : κ → MvPolynomial ι ℤ) (i : κ) :
    WittVector.truncate 22
      (WittVector.map (restoreErrors p K ρ) (aevalIdentity p (fun _ : κ => 22) S i)) =
    WittVector.truncate 22 (labelledEquations p K ρ i) := by
  apply TruncatedWittVector.ext
  intro j
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
    aevalIdentity, WittVector.coeff_mk, dite_eq_left j.isLt]
  erw [restoreErrors, eval_X]

theorem scaleErrors_coeff (sel : κ → Bool) (t : S) (F : MvPolynomial E S)
    (a : ErrorIndex κ) :
    (scaleErrors p sel t F).coeff a = t ^ Finsupp.weight (errorRate p sel) a * F.coeff a := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, mul_add]
  | monomial b c =>
    simp only [scaleErrors, eval₂Hom_monomial, Finsupp.prod, mul_pow,
      Finset.prod_mul_distrib, ← map_pow, ← pow_mul, Finset.prod_pow_eq_pow_sum,
      ← map_prod, prod_X_pow_eq_monomial, ← mul_assoc, ← map_mul, coeff_C_mul,
      coeff_monomial]
    split
    · subst b
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.mul_comm (a _),
        one_mul, mul_comm]
    · simp

theorem errorRate_le (sel : κ → Bool) (a : ErrorIndex κ) :
    Finsupp.weight (errorRate p sel) a ≤ errorWeight p a := by
  simp only [errorWeight, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  apply Finset.sum_le_sum
  intro v _
  apply Nat.mul_le_mul_left
  unfold errorRate
  split <;> simp

/-- The exact diagonal scaling pays at most 24P copies of the variable.
The argument is coefficientwise in the unscaled error polynomial. -/
theorem unscale_error (sel : κ → Bool) (g : S) (hg : g ≠ 0)
    (F : MvPolynomial E S) (b c : ℕ) (hbc : (b+24)*P ≤ c)
    (hd : C (g^c) ∣ scaleErrors p sel (g^24) F)
    (a : ErrorIndex κ) (ha : errorWeight p a < P) :
    g^(b*P) ∣ F.coeff a := by
  let e := 24*Finsupp.weight (errorRate p sel) a
  have he : e + b*P ≤ c := by
    have := errorRate_le p sel a
    rw [add_mul] at hbc
    unfold e
    omega
  obtain ⟨H,hH⟩ := hd
  have h := congrArg (fun G : MvPolynomial E S => G.coeff a) hH
  rw [scaleErrors_coeff, ← pow_mul, coeff_C_mul] at h
  apply (mul_dvd_mul_iff_left (pow_ne_zero e hg)).mp
  rw [← pow_add, show g^e * F.coeff a = _ from h]
  exact dvd_mul_of_dvd_left (pow_dvd_pow g he) _

theorem baseSlot_pair_dvd (K : Type) [Field K] (l r : ι) (hlr : l ≠ r)
    (n : ℕ) (z : idealMvPowerSeries K (fun _ : ι => 22))
    (hl : baseSlot K l ^ n ∣ z) (hr : baseSlot K r ^ n ∣ z) :
    (baseSlot K l * baseSlot K r)^n ∣ z := by
  have hpr : Prime (baseSlot K r) := X_prime
  have hne : ¬ baseSlot K r ∣ baseSlot K l := by
    intro h
    have hh := X_dvd_X.mp h
    exact hlr (congrArg (fun v : elimInr (fun _ : ι => 22) => v.1.1) hh.symm)
  obtain ⟨q,rfl⟩ := hl
  rw [mul_pow]
  exact mul_dvd_mul_left _ (hpr.pow_dvd_of_dvd_mul_left n (fun h => hne (hpr.dvd_of_dvd_pow h)) hr)

theorem unscale_pair (l r : ι) (hlr : l ≠ r) (sl sr : κ → Bool)
    (F : MvPolynomial E S) (b c : ℕ) (hbc : (b+24)*P ≤ c)
    (hl : C (baseSlot K l ^ c) ∣ scaleErrors p sl (baseSlot K l ^ 24) F)
    (hr : C (baseSlot K r ^ c) ∣ scaleErrors p sr (baseSlot K r ^ 24) F)
    (a : ErrorIndex κ) (ha : errorWeight p a < P) :
    (baseSlot K l * baseSlot K r)^(b*P) ∣ F.coeff a :=
  baseSlot_pair_dvd K l r hlr _ _
    (unscale_error p sl _ (X_ne_zero _) F b c hbc hl a ha)
    (unscale_error p sr _ (X_ne_zero _) F b c hbc hr a ha)

#print axioms scaleErrors_coeff
#print axioms scaleErrors_witt
#print axioms restoreErrors_witt
#print axioms unscale_pair
end
end Buchi.S7
