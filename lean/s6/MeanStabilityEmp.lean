import MeanStability
import MeanPlain
import MeanContact
import TailSlack

/-! §6. Return from the two counting CDF estimates to the actual lattice sum. -/
noncomputable section
namespace Buchi.S6.Mean
open Strips
open Buchi.S6.Lattice (arrays X Y signedSum X_nonneg Y_nonneg)

private theorem plain_mul (c : ℝ) (F : ℝ → ℝ → ℝ) :
    noncontact (fun x y => c * F x y) = c * noncontact F := by
  simp only [noncontact, intervalIntegral.integral_const_mul]
  ring

private theorem contact_mul (c : ℝ) (F : ℝ → ℝ → ℝ) :
    contactDomain (fun x y => c * F x y) = c * contactDomain F := by
  have hr (k : ℕ) (y : ℝ) : contactRow (fun x y => c * F x y) k y = c * contactRow F k y := by
    rw [contactRow, contactRow, intervalIntegral.integral_const_mul, mul_left_comm]
  simp only [contactDomain, hr, intervalIntegral.integral_const_mul, Finset.mul_sum]

theorem empirical_stability {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (hb : ∀ i ∈ s, 0 ≤ b i)
    {δ ε : ℝ}
    (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |emp s a b x y - s.card * jointCDF x y| ≤ δ)
    (hs : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |empSide s a b x y - s.card * (marginalCDF y - jointCDF x y)| ≤ ε) :
    |noncontact (emp s a b) - contactDomain (empSide s a b) - s.card * paperMean| ≤
      1000000 * (δ + ε) := by
  have hj : Continuous (Function.uncurry jointCDF) :=
    continuous_combination (fun i => continuous_combination (kernel_cont i))
  have hm : Continuous (fun p : ℝ × ℝ => marginalCDF p.2) := by
    unfold marginalCDF
    fun_prop
  have h1 := noncontact_stable (F := emp s a b) (G := fun x y => s.card * jointCDF x y)
    ⟨emp_inner_integrable s a b, emp_outer_integrable s a b hb⟩
    (plainReady_of_continuous (continuous_const.mul hj)) h
  have h2 := contactDomain_stable (F := empSide s a b)
    (G := fun x y => s.card * (marginalCDF y - jointCDF x y))
    ⟨empSide_integrable s a b, fun _ hk => empSide_row_integrable s a b hk⟩
    (contactReady_of_continuous (continuous_const.mul (hm.sub hj))) hs
  rw [plain_mul _ jointCDF] at h1
  rw [contact_mul _ (fun x y => marginalCDF y - jointCDF x y)] at h2
  unfold paperMean
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h1, abs_le.mp h2]

theorem signed_mean_eq (p : ℕ) [Fact p.Prime] :
    noncontact (emp (arrays p) (X p) (Y p)) -
      contactDomain (empSide (arrays p) (X p) (Y p)) = signedSum p := by
  rw [plain_emp _ _ _ (fun i _ => X_nonneg p i) (fun i _ => Y_nonneg p i),
      contact_empSide, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [contact_step _ _ (X_nonneg p i) (Y_nonneg p i)]
  rfl

theorem signed_mean (p : ℕ) [Fact p.Prime]
    (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |emp (arrays p) (X p) (Y p) x y - (arrays p).card * jointCDF x y| ≤
        (arrays p).card / (10:ℝ)^16)
    (hs : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |empSide (arrays p) (X p) (Y p) x y - (arrays p).card * (marginalCDF y - jointCDF x y)| ≤
        (arrays p).card / (10:ℝ)^15) :
    (488 / 10^6 : ℝ) * (arrays p).card ≤ signedSum p := by
  have he := empirical_stability (arrays p) (X p) (Y p) (fun i _ => Y_nonneg p i) h hs
  rw [signed_mean_eq] at he
  apply Tail.mean_sufficient
  linarith only [(abs_le.mp he).1, Nat.cast_nonneg (α := ℝ) (arrays p).card]

#print axioms signed_mean
end Buchi.S6.Mean
