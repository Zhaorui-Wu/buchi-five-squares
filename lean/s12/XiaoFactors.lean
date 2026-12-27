import XiaoFour

/-! On actual atom data one can obtain the rank-four factorization
directly, without interpolation, symmetry arguments or root extraction.
An atom with at least three marked bits contributes once globally and
once to each denominator indexed by one of its marked bits. -/
namespace Buchi.Xiao.Factors

abbrev Mark := Fin 5
abbrev Set5 := Finset Mark
variable {R : Type} [Field R] (s : Set5 → R)

def C := ∏ E : Set5, if 3 ≤ E.card then s E else 1
def D (i : Mark) := ∏ E : Set5, if 3 ≤ E.card ∧ i ∈ E then s E else 1
def V (i j : Mark) := ∏ E : Set5, if i ∈ E ∧ j ∈ E then s E else 1
def T (i j : Mark) := s {i,j} * s ({i,j} : Set5)ᶜ

private theorem per_atom (E : Set5) (i j : Mark) (hne : i ≠ j) :
    (if E = {i,j} then s E else 1) * (if E = ({i,j} : Set5)ᶜ then s E else 1) *
    (if 3 ≤ E.card ∧ i ∈ E then s E else 1) * (if 3 ≤ E.card ∧ j ∈ E then s E else 1) =
    (if i ∈ E ∧ j ∈ E then s E else 1) * (if 3 ≤ E.card then s E else 1) := by
  have ht : ({i,j} : Set5).card = 2 := by simp [hne]
  have hc : (({i,j} : Set5)ᶜ).card = 3 := by rw [Finset.card_compl, ht]; decide
  by_cases h : 3 ≤ E.card
  · have ne : E ≠ {i,j} := by rintro rfl; omega
    have iff : E = ({i,j} : Set5)ᶜ ↔ i ∉ E ∧ j ∉ E := by
      constructor
      · rintro rfl; simp
      rintro ⟨hi,hj⟩
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton]
        rintro (rfl|rfl) <;> contradiction
      · omega
    rw [ite_eq_right ne,ite_eq_left h, if_congr iff rfl rfl]
    by_cases hi : i ∈ E <;> by_cases hj : j ∈ E <;> simp [h,hi,hj]
  · have ne : E ≠ ({i,j} : Set5)ᶜ := by
      intro he
      have h' := congrArg Finset.card he
      omega
    have iff : E = {i,j} ↔ i ∈ E ∧ j ∈ E := by
      constructor
      · rintro rfl; simp
      rintro ⟨hi,hj⟩
      symm
      exact Finset.eq_of_subset_of_card_le (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption) (by omega)
    rw [ite_eq_right ne, if_congr iff rfl rfl]
    simp [h]

theorem proportional (i j : Mark) (hne : i ≠ j) :
    T s i j * D s i * D s j = V s i j * C s := by
  simpa only [T, D, C, V, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true] using
    Finset.prod_congr (s₁ := Finset.univ) rfl (fun E _ => per_atom s E i j hne)

variable (x : Mark → R) (q : Matrix Mark Mark R)
open Matrix

def actual : Matrix Mark Mark R :=
  .of fun i j => if i = j then 0 else q i j * T s i j

private theorem D_ne (hs : ∀ E, s E ≠ 0) (i : Mark) : D s i ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro u _
  split <;> simp [hs]

/-- Use a directed q, so q j i = -q i j for i ≠ j. -/
theorem kernel_eq (hs : ∀ E, s E ≠ 0)
    (hd : ∀ i j, i ≠ j → x j - x i = q i j * V s i j) :
    actual s q = pairKernel x (fun i => (D s i)⁻¹) (C s) := by
  ext i j
  simp only [actual, pairKernel, of_apply]
  split
  · next h => rw [h, sub_self, mul_zero]
  next h =>
    rw [hd i j h]
    field_simp [D_ne s hs]
    linear_combination q i j * proportional s i j h

theorem rank_on_atoms (N m : R) (hs : ∀ E, s E ≠ 0)
    (hd : ∀ i j, i ≠ j → x j - x i = q i j * V s i j)
    (hin : Function.Injective x) (hx : ∀ i, x i ≠ 0) (hN : N ≠ 0)
    (he : ∀ i : Mark, (i.val:R) = x i + N/x i - m) :
    (fromRows (actual s q) (actual s q * diagonal fun i => (i.val:R))).rank = 4 := by
  rw [kernel_eq s x q hs hd]
  apply stacked_rank x _ (C s) N m hin hx (fun i => inv_ne_zero (D_ne s hs i)) _ hN he
  apply Finset.prod_ne_zero_iff.mpr
  intro u _
  split <;> simp [hs]

#print axioms rank_on_atoms

end Buchi.Xiao.Factors
