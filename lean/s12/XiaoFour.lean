import Mathlib

/-! Rank of the five-column system in the audit of Proposition 7.4.
The assumptions on the positive branch are weakened to nonvanishing and
distinctness. Right multiplication by diag(xᵢ/pᵢ) makes each row a cubic
evaluation vector; both factors in this decomposition have full rank. -/
open Matrix Module
namespace Buchi.Xiao
noncomputable section
variable {K : Type} [Field K] (x p : Fin 5 → K) (c N m : K)

/-- K from the factorization on actual positive factor data. -/
def pairKernel : Matrix (Fin 5) (Fin 5) K :=
  .of fun i j => c*p i*p j*(x j-x i)

/-- Rows of K stacked on top of the rows of KJ, where J has diagonal 0,…,4. -/
def stacked : Matrix (Fin 5 ⊕ Fin 5) (Fin 5) K :=
  fromRows (pairKernel x p c) (pairKernel x p c * diagonal (fun i => (i.val:K)))

private def polyRows : Matrix (Fin 5 ⊕ Fin 5) (Fin 4) K :=
  fromRows (.of fun i l => c*p i * ![0,-x i,1,0] l)
    (.of fun i l => c*p i * ![-x i*N,N+x i*m,-m-x i,1] l)

private def values : Matrix (Fin 4) (Fin 5) K := .of fun l j => x j ^ l.val

private theorem factor_stacked (hx : ∀ i, x i ≠ 0) (hp : ∀ i, p i ≠ 0)
    (he : ∀ i : Fin 5, (i.val:K) = x i + N/x i - m) :
    stacked x p c * diagonal (fun i => x i/p i) = polyRows x p c N m * values x := by
  ext i j
  rw [mul_diagonal,Matrix.mul_apply]
  rcases i with i|i
  · simp [stacked,pairKernel,polyRows,values,Fin.sum_univ_succ]
    field_simp [hp j]
    ring
  · simp [stacked,pairKernel,polyRows,values,Fin.sum_univ_succ,mul_diagonal,he j]
    field_simp [hp j,hx j]
    ring

private theorem value_rank (hin : Function.Injective x) : (values x).rank = 4 := by
  let y : Fin 4 → K := x ∘ Fin.castSucc
  have hi : Function.Injective y := hin.comp (Fin.castSucc_injective _)
  have hd : (vandermonde y)ᵀ.det ≠ 0 := by
    rw [det_transpose]
    exact det_vandermonde_ne_zero_iff.mpr hi
  have hl := (values x).rank_submatrix_le id (Fin.castSucc : Fin 4 → Fin 5)
  change (vandermonde y)ᵀ.rank ≤ _ at hl
  rw [rank_of_det_ne_zero hd,Fintype.card_fin] at hl
  exact le_antisymm (values x).rank_le_height hl

private theorem polyRows_rank (hin : Function.Injective x) (hp : ∀ i, p i ≠ 0)
    (hc : c ≠ 0) (hN : N ≠ 0) : (polyRows x p c N m).rank = 4 := by
  have hΔ : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (hin.ne (by decide))
  have inj : Function.Injective (polyRows x p c N m).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    change polyRows x p c N m *ᵥ z = 0 at hz
    have htop (i : Fin 5) : -x i*z 1 + z 2 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero hc (hp i))
      have h := congrFun hz (Sum.inl i)
      simp [polyRows,mulVec,dotProduct,Fin.sum_univ_succ] at h
      linear_combination h
    have h₁ : z 1 = 0 := by
      apply mul_left_cancel₀ hΔ
      linear_combination htop 1 - htop 0
    have h₂ : z 2 = 0 := by simpa [h₁] using htop 0
    have hbot (i : Fin 5) : -x i*N*z 0 + z 3 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero hc (hp i))
      have h := congrFun hz (Sum.inr i)
      simp [polyRows,mulVec,dotProduct,Fin.sum_univ_succ,h₁,h₂] at h
      linear_combination h
    have h₀ : z 0 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero hΔ hN)
      linear_combination hbot 1 - hbot 0
    have h₃ : z 3 = 0 := by simpa [h₀] using hbot 0
    funext i
    fin_cases i <;> simp [h₀,h₁,h₂,h₃]
  rw [Matrix.rank,LinearMap.finrank_range_of_inj inj,finrank_pi,Fintype.card_fin]

theorem stacked_rank (hin : Function.Injective x) (hx : ∀ i, x i ≠ 0)
    (hp : ∀ i, p i ≠ 0) (hc : c ≠ 0) (hN : N ≠ 0)
    (he : ∀ i : Fin 5, (i.val:K) = x i + N/x i - m) : (stacked x p c).rank = 4 := by
  have hd : (diagonal fun i => x i / p i).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (hx i) (hp i)
  rw [← rank_mul_eq_left_of_det_ne_zero _ _ hd,factor_stacked x p c N m hx hp he]
  have h₁ := polyRows_rank x p c N m hin hp hc hN
  have h₂ := value_rank x hin
  have hl := rank_mul_ge (polyRows x p c N m) (values x)
  rw [Fintype.card_fin] at hl
  exact le_antisymm ((rank_mul_le_left _ _).trans h₁.le) (by omega)

#print axioms stacked_rank
end
end Buchi.Xiao
