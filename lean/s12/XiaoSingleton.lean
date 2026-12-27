import XiaoRows
import XiaoMinors
import XiaoFactors

/-! With the pair variables fixed, the corrected system is a linear
map in the five singletons. Its kernel differs from the stacked kernel
by an invertible diagonal change of input. This transports the exact
rank-four calculation on atom data to the array of Proposition 7.4. -/

open Matrix
namespace Buchi.Xiao.Params
noncomputable section
variable {K : Type} [Field K] [CharZero K] (p : Params K)

def pairWords (t : Fin 16 → K) : Fin 10 → K :=
  ![t 3,t 5,t 6,t 7,t 9,t 10,t 11,t 12,t 13,t 14]

omit [CharZero K] in
theorem singleton_mul (hb : p.β₁ = p.β₃) (t : Fin 16 → K) (s : Fin 5 → K) :
    singletonMatrix p.β₁ p.β₂ p.δ₁ p.δ₂ p.γ t *ᵥ s =
      p.corrected s *ᵥ pairWords t := by
  funext i
  fin_cases i <;>
    simp [singletonMatrix,corrected,pairWords,mulVec,dotProduct,Fin.sum_univ_succ,← hb] <;> ring

private theorem hhat_diagonal (s : Fin 5 → K) :
    diagonal (p.hhat 1) *ᵥ s = p.hhat s := by
  funext i
  rw [mulVec_diagonal]
  fin_cases i <;> simp [hhat] <;> ring

private theorem hhat_det : (diagonal (p.hhat 1)).det ≠ 0 := by
  rw [det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  fin_cases i <;> simp [hhat,p.hβ₁,p.hβ₂,p.hβ₃,p.hδ₁,p.hδ₂,p.hγ]

theorem singleton_kernel (hb : p.β₁ = p.β₃) (t : Fin 16 → K) (s : Fin 5 → K) :
    let M := skew (p.change (pairWords t))
    singletonMatrix p.β₁ p.β₂ p.δ₁ p.δ₂ p.γ t *ᵥ s = 0 ↔
      fromRows M (M * diagonal fun i => (i.val:K)) *ᵥ (p.hhat s) = 0 := by
  dsimp only
  rw [p.singleton_mul hb,p.corrected_kernel,A_mulVec_eq_zero,fromRows_mulVec,
    ← mulVec_mulVec,show (diagonal fun i : Fin 5 => (i.val:K)) *ᵥ (p.hhat s) =
      fun i => (i.val:K)*p.hhat s i by funext i; rw [mulVec_diagonal]]
  constructor
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂]
    funext i
    cases i <;> rfl
  · intro h
    exact ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩

theorem singleton_rank (hb : p.β₁ = p.β₃) (t : Fin 16 → K) :
    let M := skew (p.change (pairWords t))
    (singletonMatrix p.β₁ p.β₂ p.δ₁ p.δ₂ p.γ t).rank =
      (fromRows M (M * diagonal fun i => (i.val:K))).rank := by
  let M := skew (p.change (pairWords t))
  let B := fromRows M (M * diagonal fun i => (i.val:K))
  let C := singletonMatrix p.β₁ p.β₂ p.δ₁ p.δ₂ p.γ t
  let D := diagonal (p.hhat 1)
  have hk : C.mulVecLin.ker = (B * D).mulVecLin.ker := by
    ext s
    simp only [LinearMap.mem_ker,mulVecLin_apply,← mulVec_mulVec,D,p.hhat_diagonal]
    exact p.singleton_kernel hb t s
  have h₁ := C.mulVecLin.finrank_range_add_finrank_ker
  have h₂ := (B * D).mulVecLin.finrank_range_add_finrank_ker
  rw [hk] at h₁
  exact (show C.rank = (B*D).rank from Nat.add_right_cancel (h₁.trans h₂.symm)).trans
    (rank_mul_eq_left_of_det_ne_zero _ _ p.hhat_det)

open Factors

theorem singleton_rank_on_atoms (hb : p.β₁ = p.β₃) (t : Fin 16 → K)
    (s : Set5 → K) (x : Mark → K) (q : Matrix Mark Mark K) (N m : K)
    (hK : skew (p.change (pairWords t)) = actual s q)
    (hs : ∀ E, s E ≠ 0) (hd : ∀ i j, i ≠ j → x j - x i = q i j * V s i j)
    (hin : Function.Injective x) (hx : ∀ i, x i ≠ 0) (hN : N ≠ 0)
    (he : ∀ i : Mark, (i.val:K) = x i + N/x i - m) :
    (singletonMatrix p.β₁ p.β₂ p.δ₁ p.δ₂ p.γ t).rank = 4 := by
  rw [p.singleton_rank hb t,hK]
  exact rank_on_atoms s x q N m hs hd hin hx hN he

#print axioms singleton_kernel
#print axioms singleton_rank
#print axioms singleton_rank_on_atoms
end
end Buchi.Xiao.Params
