import ParameterConjBase
import ParameterLieTrace

open Matrix Module
open scoped Kronecker
namespace Buchi.S3
noncomputable section

variable {k n m p : Type*} [Field k] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

omit [DecidableEq p] in
private theorem conj_cancel (P : Matrix p n k) (Q : Matrix n p k)
    (hq : Q * P = 1) (A : Matrix n n k) : Q * (P * A * Q) * P = A := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hq,Matrix.one_mul,Matrix.mul_assoc,hq,Matrix.mul_one]

/-- Change of coordinates on endomorphisms. Columns of P are the new
basis vectors expressed in standard coordinates. -/
def lieConjEquiv (P : Matrix p n k) (Q : Matrix n p k)
    (hp : P * Q = 1) (hq : Q * P = 1) : Matrix n n k ≃ₗ[k] Matrix p p k where
  toFun A := P * A * Q
  invFun B := Q * B * P
  left_inv := conj_cancel P Q hq
  right_inv := conj_cancel Q P hp
  map_add' A B := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c A := by rw [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

variable [CharZero k] {a : ℕ}
    (M : Matrix m (n × n) k) (P : Matrix (Fin (a+1)) n k) (Q : Matrix n (Fin (a+1)) k)

/-- A product relation in the arbitrary basis means exactly that its
pushforward under P⊗P is a relation in the monomial basis. -/
def ConjTable : Prop :=
  ∀ x, M *ᵥ x = 0 ↔ lieTable k a *ᵥ ((P ⊗ₖ P) *ᵥ x) = 0

theorem parameterConj_mem (hp : P * Q = 1) (hq : Q * P = 1)
    (hM : ConjTable M P) (A : Matrix n n k) :
    A ∈ parameterConjSpace M ↔ P * A * Q ∈ parameterLieSpace k a := by
  have hi : P * A = (P * A * Q) * P := by rw [Matrix.mul_assoc _ Q P,hq,Matrix.mul_one]
  have hD (x : n × n → k) : (P ⊗ₖ P) *ᵥ (lieDeriv A *ᵥ x) =
      lieDeriv (P * A * Q) *ᵥ ((P ⊗ₖ P) *ᵥ x) := by
    rw [mulVec_mulVec,lieDeriv_intertwine hi,mulVec_mulVec]
  rw [← parameterConj_standard,mem_parameterConjSpace,mem_parameterConjSpace,
    lieConj_trace P Q hq]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro h y hy
    let x := (Q ⊗ₖ Q) *ᵥ y
    have hx : (P ⊗ₖ P) *ᵥ x = y := by
      rw [show x = (Q ⊗ₖ Q) *ᵥ y by rfl,mulVec_mulVec,← mul_kronecker_mul,hp,
        one_kronecker_one,one_mulVec]
    have h₀ : M *ᵥ x = 0 := (hM x).mpr (by rw [hx,hy])
    have h₁ := (hM _).mp (h x h₀)
    rwa [hD,hx] at h₁
  · intro h x hx
    apply (hM _).mpr
    rw [hD]
    exact h _ ((hM x).mp hx)

/-- Membership gives the intertwining identity without referring to
coordinates on the product space. -/
theorem parameterConj_classify (hp : P * Q = 1) (hq : Q * P = 1)
    (hM : ConjTable M P) {A : Matrix n n k} (hA : A ∈ parameterConjSpace M) :
    ∃ b c d : k, P * A = lieMatrix a b c d * P := by
  obtain ⟨ht,B,hB⟩ := (mem_parameterLieSpace _).mp
    ((parameterConj_mem M P Q hp hq hM A).mp hA)
  obtain ⟨b,c,d,he⟩ := parameterLie_classify _ B ht hB
  exact ⟨b,c,d,by rw [← he,Matrix.mul_assoc _ Q P,hq,Matrix.mul_one]⟩

/-- These are exactly the dimension and isotropic-witness hypotheses of
the small ternary form argument. -/
theorem parameterConj_dimension (ha : 0 < a)
    (hp : P * Q = 1) (hq : Q * P = 1) (hM : ConjTable M P) :
    finrank k (parameterConjSpace M) = 3 ∧
      ∃ A ∈ parameterConjSpace M, A ≠ 0 ∧ (A ^ 2).trace = 0 := by
  let e := lieConjEquiv P Q hp hq
  have he (A : Matrix n n k) :
      A ∈ parameterConjSpace M ↔ e A ∈ parameterLieSpace k a :=
    parameterConj_mem M P Q hp hq hM A
  constructor
  · have heq : parameterConjSpace M = (parameterLieSpace k a).comap e.toLinearMap :=
      Submodule.ext he
    rw [heq,(e.ofSubmodule' (parameterLieSpace k a)).finrank_eq]
    exact parameterLieSpace_finrank k ha
  · let T := lieMatrix a (1:k) 0 0
    have hT : T ≠ 0 := by
      intro h
      have hz : parameterLieMap k a (1,0,0) = parameterLieMap k a 0 :=
        h.trans (map_zero _).symm
      have h1 := congrArg Prod.fst (parameterLieMap_injective ha hz)
      exact one_ne_zero (α := k) h1
    have hmem : T ∈ parameterLieSpace k a := ⟨(1,0,0),rfl⟩
    refine ⟨e.symm T,(he _).mpr (by rwa [e.apply_symm_apply]),?_,?_⟩
    · exact fun hz => hT (e.symm.injective (hz.trans (map_zero e.symm).symm))
    · change ((Q * T * P) ^ 2).trace = 0
      rw [lieConj_trace_sq Q P hp]
      simp [T,lieMatrix_trace_sq]

#print axioms parameterConj_classify
#print axioms parameterConj_dimension
end
end Buchi.S3
