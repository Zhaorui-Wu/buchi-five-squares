import XiaoMatrix
import XiaoRank

/-! Change variables from the ten folded pair coordinates of (7.1) to
the ten entries of the skew matrix. For each omitted mark we record
the two independent combinations of the zeroth and first moments. -/
open Matrix
namespace Buchi.Xiao.Params
noncomputable section
variable {K : Type} [Field K] [CharZero K] (p : Params K) (s : Fin 5 → K) (x : Fin 10 → K)

omit [CharZero K] in
private theorem pair {a b u v : K} (c d l μ : K)
    (hc : c ≠ 0) (hd : d ≠ 0) (hne : l ≠ μ)
    (ha : a = c*(v-l*u)) (hb : b = d*(v-μ*u)) :
    (a = 0 ∧ b = 0) ↔ (u = 0 ∧ v = 0) := by
  rw [ha,hb,mul_eq_zero,mul_eq_zero,or_iff_right hc,or_iff_right hd]
  constructor
  · rintro ⟨ha,hb⟩
    have hu : u = 0 := (mul_eq_zero.mp (show (l-μ)*u = 0 by
      linear_combination hb-ha)).resolve_left (sub_ne_zero.mpr hne)
    exact ⟨hu,by simpa [hu] using ha⟩
  · rintro ⟨rfl,rfl⟩
    simp

private def m₀ (i : Fin 5) := (skew (p.change x) *ᵥ p.hhat s) i
private def m₁ (i : Fin 5) := (skew (p.change x) *ᵥ fun j => (j.val:K)*p.hhat s j) i

private theorem omit4 :
    ((p.corrected s *ᵥ x) 0 = 0 ∧ (p.corrected s *ᵥ x) 1 = 0) ↔
    (p.m₀ s x 4 = 0 ∧ p.m₁ s x 4 = 0) := by
  refine pair (-p.β₁) (p.β₂) 3 0
    (neg_ne_zero.mpr p.hβ₁) p.hβ₂ (by norm_num) ?_ ?_
  all_goals
    simp [m₀,m₁,change_apply,corrected,skew,toSkew,hhat,mulVec,dotProduct,Fin.sum_univ_succ]
    field_simp [p.hβ₁,p.hβ₂,p.hβ₃,p.hδ₁,p.hδ₂,p.hγ]
    ring

private theorem omit0 :
    ((p.corrected s *ᵥ x) 2 = 0 ∧ (p.corrected s *ᵥ x) 3 = 0) ↔
    (p.m₀ s x 0 = 0 ∧ p.m₁ s x 0 = 0) := by
  refine pair (-p.β₂) (p.β₃) 4 1
    (neg_ne_zero.mpr p.hβ₂) p.hβ₃ (by norm_num) ?_ ?_
  all_goals
    simp [m₀,m₁,change_apply,corrected,skew,toSkew,hhat,mulVec,dotProduct,Fin.sum_univ_succ]
    field_simp [p.hβ₁,p.hβ₂,p.hβ₃,p.hδ₁,p.hδ₂,p.hγ]
    ring

private theorem omit3 :
    ((p.corrected s *ᵥ x) 4 = 0 ∧ (p.corrected s *ᵥ x) 5 = 0) ↔
    (p.m₀ s x 3 = 0 ∧ p.m₁ s x 3 = 0) := by
  refine pair (p.β₁) (3*p.β₃/p.δ₂) 4 0
    p.hβ₁ (div_ne_zero (mul_ne_zero (by norm_num) p.hβ₃) p.hδ₂) (by norm_num) ?_ ?_
  all_goals
    simp [m₀,m₁,change_apply,corrected,skew,toSkew,hhat,mulVec,dotProduct,Fin.sum_univ_succ]
    field_simp [p.hβ₁,p.hβ₂,p.hβ₃,p.hδ₁,p.hδ₂,p.hγ]
    ring

private theorem omit1 :
    ((p.corrected s *ᵥ x) 6 = 0 ∧ (p.corrected s *ᵥ x) 7 = 0) ↔
    (p.m₀ s x 1 = 0 ∧ p.m₁ s x 1 = 0) := by
  refine pair (3*p.β₁/p.δ₁) (p.β₃) 4 0
    (div_ne_zero (mul_ne_zero (by norm_num) p.hβ₁) p.hδ₁) p.hβ₃ (by norm_num) ?_ ?_
  all_goals
    simp [m₀,m₁,change_apply,corrected,skew,toSkew,hhat,mulVec,dotProduct,Fin.sum_univ_succ]
    field_simp [p.hβ₁,p.hβ₂,p.hβ₃,p.hδ₁,p.hδ₂,p.hγ]
    ring

private theorem omit2 :
    ((p.corrected s *ᵥ x) 8 = 0 ∧ (p.corrected s *ᵥ x) 9 = 0) ↔
    (p.m₀ s x 2 = 0 ∧ p.m₁ s x 2 = 0) := by
  refine pair (-3*p.β₂/p.δ₁) (3*p.β₂/p.δ₂) 4 0
    (div_ne_zero (mul_ne_zero (by norm_num) p.hβ₂) p.hδ₁) (div_ne_zero (mul_ne_zero (by norm_num) p.hβ₂) p.hδ₂) (by norm_num) ?_ ?_
  all_goals
    simp [m₀,m₁,change_apply,corrected,skew,toSkew,hhat,mulVec,dotProduct,Fin.sum_univ_succ]
    field_simp [p.hβ₁,p.hβ₂,p.hβ₃,p.hδ₁,p.hδ₂,p.hγ]
    ring

/-- The exact kernel statement, in numerical word order on the left
and lexicographic pair order on the right. -/
theorem corrected_kernel :
    p.corrected s *ᵥ x = 0 ↔ A (p.hhat s) *ᵥ p.change x = 0 := by
  rw [A_mulVec_eq_zero]
  have h4 := p.omit4 s x
  have h0 := p.omit0 s x
  have h3 := p.omit3 s x
  have h1 := p.omit1 s x
  have h2 := p.omit2 s x
  constructor
  · intro he
    have h (i : Fin 5) : p.m₀ s x i = 0 ∧ p.m₁ s x i = 0 := by
      fin_cases i
      · exact h0.mp ⟨congrFun he 2,congrFun he 3⟩
      · exact h1.mp ⟨congrFun he 6,congrFun he 7⟩
      · exact h2.mp ⟨congrFun he 8,congrFun he 9⟩
      · exact h3.mp ⟨congrFun he 4,congrFun he 5⟩
      · exact h4.mp ⟨congrFun he 0,congrFun he 1⟩
    exact ⟨funext fun i => (h i).1,funext fun i => (h i).2⟩
  · rintro ⟨hu,hv⟩
    have h (i : Fin 5) : p.m₀ s x i = 0 ∧ p.m₁ s x i = 0 :=
      ⟨congrFun hu i,congrFun hv i⟩
    funext i
    fin_cases i
    · exact (h4.mpr (h 4)).1
    · exact (h4.mpr (h 4)).2
    · exact (h0.mpr (h 0)).1
    · exact (h0.mpr (h 0)).2
    · exact (h3.mpr (h 3)).1
    · exact (h3.mpr (h 3)).2
    · exact (h1.mpr (h 1)).1
    · exact (h1.mpr (h 1)).2
    · exact (h2.mpr (h 2)).1
    · exact (h2.mpr (h 2)).2

theorem corrected_rank (hs : s 0 ≠ 0) (ht : s 1 ≠ 0) : (p.corrected s).rank = 7 :=
  rank_of_ker _ (p.hhat_zero_ne hs) (p.hhat_one_ne ht) _ p.change (p.corrected_kernel s)

theorem corrected_minor (hs : s 0 ≠ 0) (ht : s 1 ≠ 0)
    {n : ℕ} (hn : 7 < n) (i j : Fin n → Fin 10) :
    ((p.corrected s).submatrix i j).det = 0 :=
  minor_eq_zero _ (p.corrected_rank s hs ht) hn i j

#print axioms corrected_kernel
#print axioms corrected_rank
#print axioms corrected_minor
end
end Buchi.Xiao.Params
