import ParameterLieMatrix

open Matrix Module
namespace Buchi.S3
noncomputable section

variable (k : Type*) [Field k] (a : ℕ)

/-- The three scalar parameters give a linear map to matrices. -/
def parameterLieMap : (k × k × k) →ₗ[k] LieMat a k where
  toFun p := lieMatrix a p.1 p.2.1 p.2.2
  map_add' p q := by
    ext j i
    simp only [lieMatrix,Matrix.of_apply,Matrix.add_apply,Prod.fst_add,Prod.snd_add]
    split_ifs <;> ring
  map_smul' s p := by
    ext j i
    simp only [lieMatrix,Matrix.of_apply,Matrix.smul_apply,Prod.smul_fst,Prod.smul_snd,
      RingHom.id_apply,smul_eq_mul]
    split_ifs <;> ring

/-- The subspace of compatible traceless operators. -/
def parameterLieSpace : Submodule k (LieMat a k) := LinearMap.range (parameterLieMap k a)

variable {k a} [CharZero k]

theorem mem_parameterLieSpace (A : LieMat a k) :
    A ∈ parameterLieSpace k a ↔ A.trace = 0 ∧ ∃ B, LieProduct A B := by
  constructor
  · rintro ⟨⟨b,c,d⟩,rfl⟩
    exact ⟨lieMatrix_trace _ _ _ _,_,lieMatrix_product _ _ _ _⟩
  · rintro ⟨ht,B,hB⟩
    obtain ⟨b,c,d,he⟩ := parameterLie_classify A B ht hB
    exact ⟨(b,c,d),he.symm⟩

theorem parameterLieMap_injective (ha : 0 < a) :
    Function.Injective (parameterLieMap k a) := by
  rintro ⟨b,c,d⟩ ⟨b',c',d'⟩ he
  change lieMatrix a b c d = lieMatrix a b' c' d' at he
  have h (i : ℕ) (r : ℤ) :
      lieEntry (lieMatrix a b c d) i r = lieEntry (lieMatrix a b' c' d') i r := by rw [he]
  have hb := h 1 (-1)
  have hc := h 0 0
  have hd := h 0 1
  have hn : (a:k) ≠ 0 := by exact_mod_cast ha.ne'
  have h₁ : 1 ≤ a := ha
  simp [lieEntry_lieMatrix,h₁,hn] at hb hc hd
  exact Prod.ext hb (Prod.ext hc hd)

theorem parameterLieSpace_finrank (k : Type*) [Field k] [CharZero k] (ha : 0 < a) :
    finrank k (parameterLieSpace k a) = 3 := by
  rw [parameterLieSpace,LinearMap.finrank_range_of_inj (parameterLieMap_injective ha)]
  simp [Module.finrank_prod]

#print axioms mem_parameterLieSpace
#print axioms parameterLieSpace_finrank
end
end Buchi.S3
