import RowCount
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-! §9. Low rows force an ideal power in every determinant coefficient. -/
namespace Buchi.S9

open Polynomial

variable {R : Type*} [CommRing R] {I : Ideal R}
    {n : Type*} [Fintype n] [DecidableEq n] {s : Finset n}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {w a : ι → ℕ} {P : ℕ}

private theorem prod_rows (f : n → R) (hc : ∀ i ∈ s, f i ∈ I) :
    ∏ i, f i ∈ I ^ s.card := by
  have hs : ∏ i ∈ s, f i ∈ I ^ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, pow_succ']
      exact Ideal.mul_mem_mul (hc _ (Finset.mem_insert_self _ _))
        (ih fun i hi => hc i (Finset.mem_insert_of_mem hi))
  rw [← Finset.prod_sdiff (Finset.subset_univ s)]
  exact Ideal.mul_mem_left _ _ hs

theorem rows_det (M : Matrix n n R) (hc : ∀ i ∈ s, ∀ j, M i j ∈ I) :
    M.det ∈ I ^ s.card := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply (I ^ s.card).sum_mem
  intro σ _
  exact Ideal.mul_mem_left _ _ (prod_rows (fun i => M i (σ i)) fun i hi => hc i hi _)

theorem rows_det_coeff (M : Matrix n n R[X]) (hc : ∀ i ∈ s, ∀ j k, (M i j).coeff k ∈ I)
    (k : ℕ) : M.det.coeff k ∈ I ^ s.card := by
  have hh : M.det ∈ I.map C ^ s.card :=
    rows_det M fun i hi j => Ideal.mem_map_C_iff.mpr (hc i hi j)
  rw [← Ideal.map_pow] at hh
  exact Ideal.mem_map_C_iff.mp hh k

theorem lowRows_det_coeff (M : Matrix (∀ i, Fin (a i)) (∀ i, Fin (a i)) R[X])
    (hc : ∀ i ∈ lowRows w a P, ∀ j k, (M i j).coeff k ∈ I) (k : ℕ) :
    M.det.coeff k ∈ I ^ (lowRows w a P).card :=
  rows_det_coeff M hc k

#print axioms lowRows_det_coeff

/-- The same ρ gives both ideal membership and the box-ratio bound. -/
theorem lowRows_det_bound {g r : ℕ} (hP : 0 < P) (hw : ∀ i, 0 < w i)
    (hlo : ∀ i, r * P < w i * a i) (hhi : ∀ i, w i * a i ≤ g * P)
    (M : Matrix (∀ i, Fin (a i)) (∀ i, Fin (a i)) R[X])
    (hc : ∀ i ∈ lowRows w a (r*P), ∀ j k, (M i j).coeff k ∈ I) :
    ∃ ρ : ℕ, 0 < ρ ∧
      Fintype.card (∀ i, Fin (a i)) * r ^ Fintype.card ι ≤
        ρ * (Fintype.card ι).factorial * g ^ Fintype.card ι ∧
      ∀ k, M.det.coeff k ∈ I ^ ρ :=
  ⟨_, lowRows_pos hlo, lowRows_ratio hP hw hlo hhi, lowRows_det_coeff M hc⟩

#print axioms lowRows_det_bound
end Buchi.S9
