import SpecializeProducts
import SpecializeEigen
open MordellPlaneCurves.Arithmetic.PlaneModel Polynomial
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers
variable {I : Type} [Fintype I] [DecidableEq I] {d k n : ℕ} {Y : ℝ}

private theorem factorialExp (n : ℕ) :
    ((n.factorial:ℕ):ℝ) ≤ Real.exp ((n:ℝ)*n) := by
  rw [Real.exp_nat_mul]
  apply (Nat.cast_le.mpr (Nat.factorial_le_pow n)).trans
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (n:ℝ)]) _

theorem detHouse (M : Matrix I I (Polynomial AA))
    (h : ∀ i j, PolyHouse (M i j) d Y) (hk : ∀ i j, (M i j).natDegree ≤ k) :
    PolyHouse M.det (d^Fintype.card I)
      (Fintype.card I * (Y+(k+1)) + (Fintype.card I:ℝ)*Fintype.card I) := by
  rw [Matrix.det_apply]
  apply PolyHouse.sum Finset.univ_nonempty _
  · intro σ _
    have hp := PolyHouse.prod Finset.univ (fun i => M (σ i) i)
      (fun i => h (σ i) i) (fun i => hk (σ i) i)
    rw [Finset.card_univ] at hp
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
    · simpa [hs] using hp
    · simpa [hs] using hp.neg
  · positivity
  · rw [Finset.card_univ,Fintype.card_perm]
    exact factorialExp _

private theorem chooseExp (n m : ℕ) : (n.choose m:ℝ) ≤ Real.exp n := by
  apply (Nat.cast_le.mpr (Nat.choose_le_two_pow n m)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← mul_one (n:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _

/-- The denominator exponent is exactly the size of a principal minor.
Only logarithmic costs of the factorial and binomial counts are paid. -/
theorem charpolyHouse (M : Matrix (Fin n) (Fin n) (Polynomial AA))
    (h : ∀ i j, PolyHouse (M i j) d Y) (hk : ∀ i j, (M i j).natDegree ≤ k)
    (j : Fin n) :
    PolyHouse (M.charpoly.coeff j.val) (d^(n-j.val))
      (((n-j.val:ℕ):ℝ) * (Y+(k+1)) + ((n-j.val:ℕ):ℝ)*(n-j.val:ℕ) + n) := by
  have he := M.charpoly_coeff_eq_sum_minors (n-j.val) (by simp)
  rw [Fintype.card_fin,Nat.sub_sub_self j.isLt.le] at he
  rw [he]
  let s := (Finset.univ : Finset (Fin n)).powersetCard (n-j.val)
  have hs : s.Nonempty := Finset.powersetCard_nonempty.mpr (by simp)
  have hc : (s.card:ℝ) ≤ Real.exp n := by
    simp only [s,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    exact chooseExp _ _
  let g := fun t : Finset (Fin n) =>
    (M.submatrix (Subtype.val : t → Fin n) (Subtype.val : t → Fin n)).det
  have hg (t) (ht : t ∈ s) : PolyHouse (g t) (d^(n-j.val))
      (((n-j.val:ℕ):ℝ) * (Y+(k+1)) + ((n-j.val:ℕ):ℝ)*(n-j.val:ℕ)) := by
    simpa only [Fintype.card_coe,(Finset.mem_powersetCard.mp ht).2] using
      detHouse (M.submatrix (Subtype.val : t → Fin n) (Subtype.val : t → Fin n))
        (fun i j => h i.val j.val) (fun i j => hk i.val j.val)
  have hp := PolyHouse.sum hs g hg (Nat.cast_nonneg n) hc
  rcases neg_one_pow_eq_or (Polynomial AA) (n-j.val) with hh|hh
  · rw [hh,one_mul]
    exact hp
  · rw [hh,neg_one_mul]
    exact hp.neg

#print axioms charpolyHouse
end Buchi.S4.Window.NF
