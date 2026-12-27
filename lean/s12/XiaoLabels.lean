import XiaoSingleton

/-! Make the word labels and signed q-matrix explicit, so the five-column
rank calculation needs no hypothesis identifying two coordinate systems. -/
open Matrix Buchi.Xiao.Factors
namespace Buchi.Xiao.Params
noncomputable section
variable {K : Type} [Field K] [CharZero K] (p : Params K)

def directed : Matrix Mark Mark K :=
  !![0,1,p.β₁,3/p.δ₁,4/p.γ;
    -1,0,1,p.β₂,3/p.δ₂;
    -p.β₁,-1,0,1,p.β₃;
    -(3/p.δ₁),-p.β₂,-1,0,1;
    -(4/p.γ),-(3/p.δ₂),-p.β₃,-1,0]

variable (s : Set5 → K)

def wordTable : Fin 16 → K :=
  let t (E : Set5) := s E * s Eᶜ
  ![t ∅,t {0},t {1},T s 0 1,t {2},T s 0 2,T s 1 2,T s 3 4,
    t {3},T s 0 3,T s 1 3,T s 2 4,T s 2 3,T s 1 4,T s 0 4,t {4}]

theorem numeric_kernel :
    skew (p.change (pairWords (wordTable s))) = actual s p.directed := by
  have sym (i j : Mark) : T s i j = T s j i := by unfold T; rw [Finset.pair_comm i j]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew,change_apply,toSkew,pairWords,wordTable,actual,directed] <;> rw [sym] <;> exact Or.inl rfl

theorem numeric_rank (hb : p.β₁ = p.β₃)
    (x : Mark → K) (N m : K) (hs : ∀ E, s E ≠ 0)
    (hd : ∀ i j, i ≠ j → x j - x i = p.directed i j * V s i j)
    (hin : Function.Injective x) (hx : ∀ i, x i ≠ 0) (hN : N ≠ 0)
    (he : ∀ i : Mark, (i.val:K) = x i + N/x i - m) :
    (singletonMatrix p.β₁ p.β₂ p.δ₁ p.δ₂ p.γ (wordTable s)).rank = 4 :=
  p.singleton_rank_on_atoms hb _ s x p.directed N m (p.numeric_kernel s) hs hd hin hx hN he

#print axioms numeric_rank

end
end Buchi.Xiao.Params
