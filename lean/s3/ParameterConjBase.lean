import ParameterLieKernel

/-! The linear equations for a product table with arbitrary row labels.
In particular, no hypothesis that its rows be independent is required. -/

open Matrix
open scoped Kronecker
namespace Buchi.S3
noncomputable section

variable {k n m : Type*} [Field k] [Fintype n] [DecidableEq n]

/-- Infinitesimal action on ordered pairs of basis vectors, in the
column convention. -/
def lieDeriv (A : Matrix n n k) : Matrix (n × n) (n × n) k :=
  A ⊗ₖ (1 : Matrix n n k) + (1 : Matrix n n k) ⊗ₖ A

omit [Fintype n] in
theorem lieDeriv_add (A B : Matrix n n k) : lieDeriv (A+B) = lieDeriv A + lieDeriv B := by
  rw [lieDeriv,lieDeriv,lieDeriv,add_kronecker,kronecker_add]
  abel

omit [Fintype n] in
theorem lieDeriv_smul (c : k) (A : Matrix n n k) : lieDeriv (c • A) = c • lieDeriv A := by
  rw [lieDeriv,smul_kronecker,kronecker_smul,← smul_add,lieDeriv]

/-- Trace zero and preservation of all relations among products. -/
def parameterConjSpace (M : Matrix m (n × n) k) : Submodule k (Matrix n n k) where
  carrier := {A | A.trace = 0 ∧ ∀ x, M *ᵥ x = 0 → M *ᵥ (lieDeriv A *ᵥ x) = 0}
  zero_mem' := by simp [lieDeriv]
  add_mem' := by
    rintro A B ⟨hA,hA'⟩ ⟨hB,hB'⟩
    refine ⟨by rw [trace_add,hA,hB,add_zero],fun x hx => ?_⟩
    rw [lieDeriv_add,add_mulVec,mulVec_add,hA' _ hx,hB' _ hx,add_zero]
  smul_mem' := by
    rintro c A ⟨hA,hA'⟩
    refine ⟨by rw [trace_smul,hA,smul_zero],fun x hx => ?_⟩
    rw [lieDeriv_smul,smul_mulVec,mulVec_smul,hA' _ hx,smul_zero]

theorem mem_parameterConjSpace (M : Matrix m (n × n) k) (A : Matrix n n k) :
    A ∈ parameterConjSpace M ↔
      A.trace = 0 ∧ ∀ x, M *ᵥ x = 0 → M *ᵥ (lieDeriv A *ᵥ x) = 0 := Iff.rfl

theorem lieTableAct_eq_deriv {a : ℕ} (A : LieMat a k) :
    lieTableAct A = lieTable k a * lieDeriv A := by
  rw [lieDeriv,Matrix.mul_add]
  ext r ⟨i,j⟩
  rw [lieTableAct,Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,
    Fintype.sum_prod_type,Fintype.sum_prod_type_right]
  simp [Matrix.one_apply]

theorem parameterConj_standard [CharZero k] (a : ℕ) :
    parameterConjSpace (lieTable k a) = parameterLieSpace k a := by
  ext A
  rw [mem_parameterConjSpace,mem_parameterLieSpace_kernel,lieTableAct_eq_deriv]
  simp only [mulVec_mulVec]

variable {p : Type*} [Fintype p] [DecidableEq p]

theorem lieDeriv_intertwine {A : Matrix n n k} {B : Matrix p p k} {P : Matrix p n k}
    (h : P * A = B * P) :
    (P ⊗ₖ P) * lieDeriv A = lieDeriv B * (P ⊗ₖ P) := by
  rw [lieDeriv,lieDeriv,Matrix.mul_add,Matrix.add_mul]
  simp only [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,h]

omit [DecidableEq p] in
theorem lieConj_trace (P : Matrix p n k) (Q : Matrix n p k)
    (hq : Q * P = 1) (A : Matrix n n k) : (P * A * Q).trace = A.trace := by
  rw [Matrix.trace_mul_cycle,hq,Matrix.one_mul]

theorem lieConj_trace_sq (P : Matrix p n k) (Q : Matrix n p k)
    (hq : Q * P = 1) (A : Matrix n n k) : ((P * A * Q) ^ 2).trace = (A ^ 2).trace := by
  have he : (P * A * Q) ^ 2 = P * (A ^ 2) * Q := by
    rw [sq,sq,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Q P,hq,Matrix.mul_one,
      Matrix.mul_assoc P A A]
  rw [he,lieConj_trace _ _ hq]

#print axioms parameterConj_standard
end
end Buchi.S3
