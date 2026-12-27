import Mathlib
open Matrix Module
noncomputable section
namespace Buchi.S4

variable {R K F : Type} [CommRing R] [Field K] [Field F] [Algebra K F] {n : ℕ}

/-- Each entry is one determinant, without a division by the discriminant. -/
theorem adjugateEntry (G T : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (G.adjugate * T) i j = (G.updateCol i (fun l => T l j)).det := by
  rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec]
  rfl

/-- A twisted trace pairing and the ordinary one determine multiplication
in the generic fiber. The unscaled numerator is the matrix adj(G) T. -/
theorem traceAction [Algebra.IsSeparable K F] (b : Basis (Fin n) K F)
    (φ : R →+* K) (G T : Matrix (Fin n) (Fin n) R) (z : F)
    (hg : ∀ i j, φ (G i j) = Algebra.trace K F (b i * b j))
    (ht : ∀ i j, φ (T i j) = Algebra.trace K F (z * b j * b i)) :
    G.det ≠ 0 ∧ φ.mapMatrix (G.adjugate * T) =
      Algebra.leftMulMatrix b (algebraMap K F (φ G.det) * z) := by
  have : Module.Finite K F := Module.Finite.of_basis b
  have hG : φ.mapMatrix G = Algebra.traceMatrix K b := by
    ext i j
    exact hg i j
  have hT : φ.mapMatrix T = φ.mapMatrix G * Algebra.leftMulMatrix b z := by
    rw [hG]
    ext i j
    change φ (T i j) = _
    rw [ht,Matrix.mul_apply]
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    exact (congrFun (Algebra.traceMatrix_of_basis_mulVec b (z * b j)) i).symm
  constructor
  · intro h
    have hd := Algebra.discr_not_zero_of_basis K b
    rw [Algebra.discr_def,← hG,← RingHom.map_det,h,map_zero] at hd
    exact hd rfl
  · rw [map_mul, RingHom.map_adjugate,hT,← Matrix.mul_assoc,Matrix.adjugate_mul,
      ← RingHom.map_det,smul_mul_assoc,one_mul,← Algebra.smul_def,map_smul]

#print axioms traceAction
end Buchi.S4
