import BranchRRIso
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! A linear determinantal representation for a base-point-free triple.
The entries of its two coefficient matrices are ordinary coordinates in
a fixed basis of the twisted Riemann--Roch space. -/
open AlgebraicFunctionFields.V Module MvPolynomial
namespace Buchi.S2
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {d : ℕ}

def rrMatrix (A B : Matrix (Fin d) (Fin d) k) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin 3) k) :=
  Matrix.of fun i j =>
    C ((1 : Matrix (Fin d) (Fin d) k) i j) * X 2 - C (A i j) * X 0 - C (B i j) * X 1

theorem rrMatrix_hom (A B : Matrix (Fin d) (Fin d) k) :
    (rrMatrix A B).det.IsHomogeneous d := by
  have hm (i j : Fin d) : ((rrMatrix A B) i j).IsHomogeneous 1 :=
    ((isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)).sub (isHomogeneous_C_mul_X _ _)
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hp : (∏ i, (rrMatrix A B) (σ i) i).IsHomogeneous d := by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ : Fin d => 1)
      (fun i _ => hm (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h
  · rw [h,one_smul]
    exact hp
  · rw [h,Units.neg_smul,one_smul]
    exact hp.neg

theorem rrMatrix_axis (A B : Matrix (Fin d) (Fin d) k) :
    aeval ![(0:k),0,1] (rrMatrix A B).det = 1 := by
  rw [AlgHom.map_det]
  change ((rrMatrix A B).map (aeval ![(0:k),0,1])).det = 1
  have he : (rrMatrix A B).map (aeval ![(0:k),0,1]) = 1 := by
    ext i j
    simp [rrMatrix]
  rw [he,Matrix.det_one]

theorem rrMatrix_mem (A B : Matrix (Fin d) (Fin d) k) (v : Fin d → F)
    (hn : v ≠ 0) (f g h : F)
    (he : ∀ j, h * v j = f * (∑ i, algebraMap k F (A i j) * v i) +
                        g * (∑ i, algebraMap k F (B i j) * v i)) :
    aeval ![f,g,h] (rrMatrix A B).det = 0 := by
  rw [AlgHom.map_det]
  change ((rrMatrix A B).map (aeval ![f,g,h])).det = 0
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨v,hn,?_⟩
  ext j
  simp only [Matrix.vecMul,dotProduct,Matrix.map_apply,rrMatrix,Matrix.of_apply,
    Matrix.one_apply,map_sub,map_mul,aeval_C,aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one,
    show ![f,g,h] 2 = h from rfl,apply_ite,map_zero,map_one,
    mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
  simp only [ite_mul,one_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  have ha (M : Matrix (Fin d) (Fin d) k) (x : F) :
      ∑ i, v i * (algebraMap k F (M i j) * x) = x * (∑ i, algebraMap k F (M i j) * v i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [ha,ha,mul_comm (v j),he]
  ring

variable [IsAlgClosed k] [submoduleInProof_4 k F] {S : Dv k F} {f g h : F}

theorem rr_matrix (hf : f ≠ 0) (hg : g ≠ 0)
    (hs : S = -(natDegreeBound k f ⊓ natDegreeBound k g)) (hh : h ∈ pImpl S) :
    ∃ (U : Dv k F) (w : Basis (Fin S.degree.toNat) k (pImpl (S+U)))
      (A B : Matrix (Fin S.degree.toNat) (Fin S.degree.toNat) k),
      U.degree = (genusImpl k F : ℤ) - 1 ∧ pImpl U = ⊥ ∧
      ∀ j, h * (w j).val = f * (∑ i, algebraMap k F (A i j) * (w i).val) +
                           g * (∑ i, algebraMap k F (B i j) * (w i).val) := by
  obtain ⟨U,hd,hu⟩ := rrTwist_exists k F
  obtain ⟨hm,hn⟩ := rrPencil_mem hf hg hs
  have hdim : finrank k (pImpl (S+U)) = S.degree.toNat := by
    rw [← rrTwist_rank hd hu hf hm,Int.toNat_natCast]
  let w := Module.finBasisOfFinrankEq k (pImpl (S+U)) hdim
  choose p hp using fun j => (rrPencil_bijective hd hu hf hg hs hm hn).surjective
    (rrTimes U hh (w j))
  let A := Matrix.of (fun i j => w.repr (p j).1 i)
  let B := Matrix.of (fun i j => w.repr (p j).2 i)
  have hv (x : pImpl (S+U)) :
      (∑ i, algebraMap k F (w.repr x i) * (w i).val) = x.val := by
    have hl := congrArg (pImpl (S+U)).subtype (w.sum_repr x)
    rw [map_sum] at hl
    simpa only [map_smul,Submodule.subtype_apply,Algebra.smul_def] using hl
  refine ⟨U,w,A,B,hd,hu,fun j => ?_⟩
  simp only [A,B,Matrix.of_apply,hv]
  exact congrArg Subtype.val (hp j).symm

theorem rr_plane (hf : f ≠ 0) (hg : g ≠ 0)
    (hs : S = -(natDegreeBound k f ⊓ natDegreeBound k g)) (hd : 0 < S.degree)
    (hh : h ∈ pImpl S) :
    ∃ P : MvPolynomial (Fin 3) k, P.IsHomogeneous S.degree.toNat ∧
      aeval ![(0:k),0,1] P = 1 ∧ aeval ![f,g,h] P = 0 := by
  obtain ⟨U,w,A,B,_,_,he⟩ := rr_matrix hf hg hs hh
  refine ⟨_,rrMatrix_hom A B,rrMatrix_axis A B,
    rrMatrix_mem A B (fun j => (w j).val) ?_ _ _ _ he⟩
  intro hz
  let j : Fin S.degree.toNat := ⟨0,by omega⟩
  exact w.ne_zero j (Subtype.ext (congrFun hz j))

#print axioms rr_plane
#print axioms rr_matrix
#print axioms rrMatrix_mem
end
end Buchi.S2
