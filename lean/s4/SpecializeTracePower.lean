import Mathlib
open Matrix Module
noncomputable section
namespace Buchi.S4
variable {A K F : Type} [CommRing A] [Field K] [Field F] [Algebra K F] {n : ℕ}

/-- Multiplication by the monic plane ordinate in the power basis. -/
def planeCompanion (p : Fin n → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => if j.val + 1 = n then -p i else if i.val = j.val + 1 then 1 else 0

theorem planeAction (p : Fin n → A) (φ : A →+* K) (y : F)
    (v : Basis (Fin n) K F) (hv : ∀ i, v i = y^i.val)
    (h : y^n + ∑ i : Fin n, algebraMap K F (φ (p i)) * y^i.val = 0) :
    φ.mapMatrix (planeCompanion p) = Algebra.leftMulMatrix v y := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul,hv,← pow_succ',RingHom.mapMatrix_apply,
    Matrix.map_apply,planeCompanion,Matrix.of_apply]
  split_ifs with hlast hnext
  · rw [hlast,eq_neg_of_add_eq_zero_left h,map_neg,map_neg,map_sum,Finsupp.neg_apply,
      Finsupp.finsetSum_apply]
    simp_rw [← hv,← Algebra.smul_def,map_smul]
    simp [Basis.repr_self,Finsupp.single_apply]
  · rw [← hnext,← hv]
    simp
  · let t : Fin n := ⟨j.val+1,lt_of_le_of_ne j.isLt hlast⟩
    have ht : i ≠ t := fun e => hnext (congrArg Fin.val e)
    rw [show y^(j.val+1) = v t from (hv t).symm]
    simp [Basis.repr_self,ht]

/-- Trace Gram matrix for the power basis. -/
def planeGram (p : Fin n → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => ((planeCompanion p)^(i.val+j.val)).trace

/-- Multiplication by the integral discriminant numerator N(ξ,y). -/
def planeNumerator (p N : Fin n → A) : Matrix (Fin n) (Fin n) A :=
  ∑ i : Fin n, N i • (planeCompanion p)^i.val

theorem gramAction (p : Fin n → A) (φ : A →+* K) (y : F)
    (v : Basis (Fin n) K F) (hv : ∀ i, v i = y^i.val)
    (ha : φ.mapMatrix (planeCompanion p) = Algebra.leftMulMatrix v y) :
    φ.mapMatrix (planeGram p) = Algebra.traceMatrix K v := by
  ext i j
  rw [RingHom.mapMatrix_apply,Matrix.map_apply,planeGram,Matrix.of_apply,
    Algebra.traceMatrix_apply, Algebra.traceForm_apply,hv,hv,← pow_add,
    Algebra.trace_eq_matrix_trace v, map_pow,← ha,← map_pow]
  simp [Matrix.trace]

theorem numeratorAction (p N : Fin n → A) (φ : A →+* K) (y : F)
    (v : Basis (Fin n) K F)
    (ha : φ.mapMatrix (planeCompanion p) = Algebra.leftMulMatrix v y) :
    φ.mapMatrix (planeNumerator p N) = Algebra.leftMulMatrix v
      (∑ i : Fin n, algebraMap K F (φ (N i)) * y^i.val) := by
  rw [planeNumerator,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Algebra.smul_def,map_smul (Algebra.leftMulMatrix v),map_pow (Algebra.leftMulMatrix v),
    ← ha,← map_pow φ.mapMatrix]
  ext r s
  simp

#print axioms planeAction
#print axioms gramAction
#print axioms numeratorAction
end Buchi.S4
