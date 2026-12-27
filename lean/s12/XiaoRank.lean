import Mathlib

/-! The skew-coordinate form of the rank obstruction in Proposition 7.2.
We order the entries as 01, 02, 03, 04, 12, 13, 14, 23, 24, 34.
The input h denotes the already signed singleton vector. -/
open Matrix Module
namespace Buchi.Xiao
noncomputable section
variable {K : Type} [Field K]

def skew (x : Fin 10 → K) : Matrix (Fin 5) (Fin 5) K :=
  !![0,x 0,x 1,x 2,x 3;
    -x 0,0,x 4,x 5,x 6;
    -x 1,-x 4,0,x 7,x 8;
    -x 2,-x 5,-x 7,0,x 9;
    -x 3,-x 6,-x 8,-x 9,0]

private def rows (g : Fin 5 → K) : Matrix (Fin 5) (Fin 10) K :=
  !![g 1,g 2,g 3,g 4,0,0,0,0,0,0;
    -g 0,0,0,0,g 2,g 3,g 4,0,0,0;
    0,-g 0,0,0,-g 1,0,0,g 3,g 4,0;
    0,0,-g 0,0,0,-g 1,0,-g 2,0,g 4;
    0,0,0,-g 0,0,0,-g 1,0,-g 2,-g 3]

def A (h : Fin 5 → K) : Matrix (Fin 10) (Fin 10) K :=
  let B := rows h
  let D := rows fun i => (i.val:K)*h i
  Matrix.of ![B 0,B 1,B 2,B 3,B 4,D 0,D 1,D 2,D 3,D 4]

private theorem rows_apply (h : Fin 5 → K) (x : Fin 10 → K) (i : Fin 5) :
    rows h i ⬝ᵥ x = (skew x *ᵥ h) i := by
  fin_cases i <;> simp [rows,skew,mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem A_mulVec_eq_zero (h : Fin 5 → K) (x : Fin 10 → K) :
    A h *ᵥ x = 0 ↔ skew x *ᵥ h = 0 ∧ skew x *ᵥ (fun i => (i.val:K)*h i) = 0 := by
  let jh := fun i : Fin 5 => (i.val:K)*h i
  constructor
  · intro he
    constructor
    · funext i
      rw [← rows_apply]
      fin_cases i
      · exact congrFun he 0
      · exact congrFun he 1
      · exact congrFun he 2
      · exact congrFun he 3
      · exact congrFun he 4
    · funext i
      rw [← rows_apply]
      fin_cases i
      · exact congrFun he 5
      · exact congrFun he 6
      · exact congrFun he 7
      · exact congrFun he 8
      · exact congrFun he 9
  rintro ⟨ha,hb⟩
  have ha' (i : Fin 5) : rows h i ⬝ᵥ x = 0 := by rw [rows_apply,ha]; rfl
  have hb' (i : Fin 5) : rows jh i ⬝ᵥ x = 0 := by rw [rows_apply,hb]; rfl
  funext i
  fin_cases i
  · exact ha' 0
  · exact ha' 1
  · exact ha' 2
  · exact ha' 3
  · exact ha' 4
  · exact hb' 0
  · exact hb' 1
  · exact hb' 2
  · exact hb' 3
  · exact hb' 4

/-- Restrict the skew form to the three coordinates complementary to
the first two. When h₀ h₁ ≠ 0 the restriction determines it uniquely. -/
private def tailMap (h : Fin 5 → K) :
    LinearMap.ker (A h).mulVecLin →ₗ[K] (Fin 3 → K) where
  toFun x := ![x.val 7,x.val 8,x.val 9]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' a x := by ext i; fin_cases i <;> rfl

private theorem tailMap_injective (h : Fin 5 → K) (h₀ : h 0 ≠ 0) (h₁ : h 1 ≠ 0) :
    Function.Injective (tailMap h) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x,hx⟩ hz
  have a : x 7 = 0 := congrFun hz 0
  have b : x 8 = 0 := congrFun hz 1
  have c : x 9 = 0 := congrFun hz 2
  obtain ⟨hm,hn⟩ := (A_mulVec_eq_zero h x).mp hx
  have p : x 4 = 0 := by
    simpa [skew,mulVec,dotProduct,Fin.sum_univ_succ,a,b,h₁] using congrFun hn 2
  have q : x 5 = 0 := by
    simpa [skew,mulVec,dotProduct,Fin.sum_univ_succ,a,c,h₁] using congrFun hn 3
  have r : x 6 = 0 := by
    simpa [skew,mulVec,dotProduct,Fin.sum_univ_succ,b,c,h₁] using congrFun hn 4
  have t : x 0 = 0 := by
    simpa [skew,mulVec,dotProduct,Fin.sum_univ_succ,p,q,r,h₀] using congrFun hm 1
  have u : x 1 = 0 := by
    simpa [skew,mulVec,dotProduct,Fin.sum_univ_succ,p,a,b,h₀] using congrFun hm 2
  have v : x 2 = 0 := by
    simpa [skew,mulVec,dotProduct,Fin.sum_univ_succ,q,a,c,h₀] using congrFun hm 3
  have w : x 3 = 0 := by
    simpa [skew,mulVec,dotProduct,Fin.sum_univ_succ,r,b,c,h₀] using congrFun hm 4
  apply Subtype.ext
  change x = 0
  funext i
  fin_cases i <;> simp [a,b,c,p,q,r,t,u,v,w]

private def extend (h : Fin 5 → K) (a b c : K) : Fin 10 → K :=
  ![(a*h 2*h 3 + 2*b*h 2*h 4 + c*h 3*h 4)/(h 0*h 1),
    (-2*a*h 3-3*b*h 4)/h 0, (a*h 2-3*c*h 4)/h 0, (b*h 2+2*c*h 3)/h 0,
    (3*a*h 3+4*b*h 4)/h 1, (-2*a*h 2+4*c*h 4)/h 1, (-2*b*h 2-3*c*h 3)/h 1,
    a,b,c]

set_option maxHeartbeats 1000000 in
private theorem extend_mem (h : Fin 5 → K) (h₀ : h 0 ≠ 0) (h₁ : h 1 ≠ 0)
    (a b c : K) : A h *ᵥ extend h a b c = 0 := by
  rw [A_mulVec_eq_zero]
  constructor <;> funext i <;> fin_cases i <;>
    simp [skew,extend,mulVec,dotProduct,Fin.sum_univ_succ] <;> field_simp <;> ring

theorem kernel_dimension (h : Fin 5 → K) (h₀ : h 0 ≠ 0) (h₁ : h 1 ≠ 0) :
    finrank K (LinearMap.ker (A h).mulVecLin) = 3 := by
  have hf : Function.Surjective (tailMap h) := by
    intro z
    refine ⟨⟨_,extend_mem h h₀ h₁ (z 0) (z 1) (z 2)⟩,?_⟩
    funext i
    fin_cases i <;> rfl
  rw [(LinearEquiv.ofBijective _ ⟨tailMap_injective h h₀ h₁,hf⟩).finrank_eq]
  simp

theorem A_rank (h : Fin 5 → K) (h₀ : h 0 ≠ 0) (h₁ : h 1 ≠ 0) : (A h).rank = 7 := by
  have hd := (A h).mulVecLin.finrank_range_add_finrank_ker
  rw [kernel_dimension h h₀ h₁,finrank_pi,Fintype.card_fin] at hd
  unfold Matrix.rank
  omega

/-- Transport the result through any invertible change of pair variables.
No linear combination of rows is assumed invertible without proof: the
hypothesis is equality of the full solution spaces in these coordinates. -/
theorem rank_of_ker (h : Fin 5 → K) (h₀ : h 0 ≠ 0) (h₁ : h 1 ≠ 0)
    (M : Matrix (Fin 10) (Fin 10) K) (e : (Fin 10 → K) ≃ₗ[K] (Fin 10 → K))
    (hM : ∀ x, M *ᵥ x = 0 ↔ A h *ᵥ (e x) = 0) : M.rank = 7 := by
  have hk : M.mulVecLin.ker = ((A h).mulVecLin.comp e.toLinearMap).ker := by
    ext x
    exact hM x
  have hm := M.mulVecLin.finrank_range_add_finrank_ker
  have ha := ((A h).mulVecLin.comp e.toLinearMap).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp_of_range_eq_top _ e.range] at ha
  rw [hk] at hm
  exact (Nat.add_right_cancel (hm.trans ha.symm)).trans (A_rank h h₀ h₁)

theorem minor_eq_zero (M : Matrix (Fin 10) (Fin 10) K) (hr : M.rank = 7)
    {n : ℕ} (hn : 7 < n) (i j : Fin n → Fin 10) : (M.submatrix i j).det = 0 := by
  by_contra hd
  have h := M.rank_submatrix_le i j
  rw [Matrix.rank_of_det_ne_zero hd,Fintype.card_fin,hr] at h
  exact hn.not_ge h

#print axioms rank_of_ker
#print axioms minor_eq_zero
end
end Buchi.Xiao
