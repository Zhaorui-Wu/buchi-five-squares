import LowRowDet
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! §9. B l d tracks l charged factors and degree d simultaneously.
The determinant parameter t itself has weight zero. -/
namespace Buchi.S9

open Polynomial

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    {B : ℕ → ℕ → AddSubgroup R}
    (hone : (1 : R) ∈ B 0 0)
    (hmul : ∀ {l m d e : ℕ} {x y : R},
      x ∈ B l d → y ∈ B m e → x * y ∈ B (l+m) (d+e))

omit [Fintype n] in
include hone hmul in
private theorem graded_prod_coeff (f : n → R[X]) (l d : n → ℕ)
    (hf : ∀ i k, (f i).coeff k ∈ B (l i) (d i)) (t : Finset n) (k : ℕ) :
    (∏ i ∈ t, f i).coeff k ∈ B (∑ i ∈ t, l i) (∑ i ∈ t, d i) := by
  induction t using Finset.induction_on generalizing k with
  | empty =>
    cases k <;> simp [hone, coeff_one]
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, coeff_mul]
    exact sum_mem fun _ _ => hmul (hf i _) (ih _)

include hone hmul in
theorem graded_det_coeff (M : Matrix n n R[X]) (s : Finset n) (wt : n → ℕ) (D : ℕ)
    (hc : ∀ i j, M i j ≠ 0 → ∃ d : ℕ, d + wt i = D + wt j ∧
      ∀ k, (M i j).coeff k ∈ B (if i ∈ s then 1 else 0) d)
    (k : ℕ) : M.det.coeff k ∈ B s.card (D * Fintype.card n) := by
  rw [← Matrix.det_transpose, Matrix.det_apply, finsetSum_coeff]
  apply sum_mem
  intro σ _
  simp only [Matrix.transpose_apply, Units.smul_def, coeff_smul]
  apply AddSubgroup.zsmul_mem
  by_cases hz : ∃ i, M i (σ i) = 0
  · obtain ⟨i, hi⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
    simp
  push Not at hz
  choose d hd hb using fun i => hc i (σ i) (hz i)
  have hdeg : ∑ i, d i = D * Fintype.card n := by
    have h := Finset.sum_congr (rfl : (Finset.univ : Finset n) = Finset.univ)
      (fun i _ => hd i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ wt,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm] at h
    exact Nat.add_right_cancel h
  have hrow : (∑ i, if i ∈ s then 1 else 0) = s.card := by
    rw [← Finset.sum_filter]
    simp
  exact hdeg ▸ hrow ▸ graded_prod_coeff hone hmul _ _ _ hb Finset.univ k

variable {σ : Type*} {I : Ideal (MvPolynomial σ R)}

/-- Homogenized entries. There is no sign or degree assumption for zero entries.
    The support form of the hypothesis avoids natural truncated subtraction. -/
theorem weighted_det_coeff (M : Matrix n n (MvPolynomial σ R)[X])
    (s : Finset n) (wt : n → ℕ) (D : ℕ) (v : σ → ℕ)
    (hc : ∀ i ∈ s, ∀ j k, (M i j).coeff k ∈ I)
    (hd : ∀ i j k b, ((M i j).coeff k).coeff b ≠ 0 →
      Finsupp.weight v b + wt i = D + wt j) (k : ℕ) :
    M.det.coeff k ∈ I ^ s.card ∧
    (M.det.coeff k).IsWeightedHomogeneous v (D * Fintype.card n) := by
  let H (l d : ℕ) : AddSubgroup (MvPolynomial σ R) :=
    (I ^ l).toAddSubgroup ⊓ (MvPolynomial.weightedHomogeneousSubmodule R v d).toAddSubgroup
  change M.det.coeff k ∈ H s.card (D * Fintype.card n)
  apply graded_det_coeff (B := H) _ _ M s wt D _ k
  · exact ⟨show (1 : MvPolynomial σ R) ∈ I ^ 0 by simp,
      MvPolynomial.isWeightedHomogeneous_one R v⟩
  · intro l m d e x y hx hy
    have hxd : x.IsWeightedHomogeneous v d := hx.2
    have hye : y.IsWeightedHomogeneous v e := hy.2
    exact ⟨show x * y ∈ I ^ (l+m) by rw [pow_add]; exact Ideal.mul_mem_mul hx.1 hy.1,
      hxd.mul hye⟩
  · intro i j hne
    have hn : ∃ k, (M i j).coeff k ≠ 0 := by
      by_contra! h
      exact hne (Polynomial.ext fun k => by simp [h])
    obtain ⟨k, hk⟩ := hn
    obtain ⟨b, hb⟩ := MvPolynomial.exists_coeff_ne_zero hk
    refine ⟨_, hd i j k b hb, fun k' => ⟨?_, ?_⟩⟩
    · change (M i j).coeff k' ∈ I ^ (if i ∈ s then 1 else 0)
      by_cases hi : i ∈ s
      · simpa [hi] using hc i hi j k'
      · simp [hi]
    · show ((M i j).coeff k').IsWeightedHomogeneous v (Finsupp.weight v b)
      intro b' hb'
      exact Nat.add_right_cancel ((hd i j k' b' hb').trans (hd i j k b hb).symm)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w a : ι → ℕ} {P : ℕ}

/-- The cutoff w and the row/column weight wt may differ in the first determinant. -/
theorem weighted_lowRows_det_coeff
    (M : Matrix (∀ i, Fin (a i)) (∀ i, Fin (a i)) (MvPolynomial σ R)[X])
    (wt : (∀ i, Fin (a i)) → ℕ) (D : ℕ) (v : σ → ℕ)
    (hc : ∀ i ∈ lowRows w a P, ∀ j k, (M i j).coeff k ∈ I)
    (hd : ∀ i j k b, ((M i j).coeff k).coeff b ≠ 0 →
      Finsupp.weight v b + wt i = D + wt j) (k : ℕ) :
    M.det.coeff k ∈ I ^ (lowRows w a P).card ∧
    (M.det.coeff k).IsWeightedHomogeneous v (D * ∏ i, a i) := by
  simpa only [Fintype.card_pi, Fintype.card_fin] using
    weighted_det_coeff M (lowRows w a P) wt D v hc hd k

#print axioms weighted_lowRows_det_coeff
end Buchi.S9
