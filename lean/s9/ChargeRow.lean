import Charge
open Polynomial
namespace Buchi.S9
noncomputable section

abbrev Idx (m : ℕ) := Bool × Fin m

def wt {m : ℕ} (p : ℕ) (e : Idx m → ℕ) : ℕ :=
  ∑ i, cost p i.1 i.2.val * e i

variable {S : Type} [CommRing S] {m : ℕ} (p : ℕ) [Fact p.Prime]
    (u v : Bool → WittVector p S)

def doubleMon (e : Idx m → ℕ) : S[X] :=
  ∏ i, (dilate p i.1 (u i.1) + dilate p i.1 (v i.1)).coeff i.2.val ^ e i

theorem order_double (e : Idx m → ℕ) :
    X^(wt p e) ∣ doubleMon p u v e := by
  rw [wt, ← Finset.prod_pow_eq_pow_sum, doubleMon]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd (add_cost p _ _ _ _) _

/-- In the double Witt translation, the row at charge n only uses
    single derivatives of cost ≤ n, with scalar coefficients.
    S may itself contain indeterminates for both increments. -/
theorem low_row {ι : Type} (s : Finset ι) (e : ι → Idx m → ℕ)
    (D : ι → S) (n : ℕ) :
    (∑ i ∈ s, C (D i) * doubleMon p u v (e i)).coeff n =
      ∑ i ∈ s with wt p (e i) ≤ n, D i * (doubleMon p u v (e i)).coeff n := by
  rw [finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_C_mul]
  split
  · rfl
  · rw [(X_pow_dvd_iff.mp (order_double p u v (e i))) n (by omega), mul_zero]

#print axioms low_row
end
end Buchi.S9
