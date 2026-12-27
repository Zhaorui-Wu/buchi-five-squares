import Mathlib

/-! §11.1. The moment matrix supplies a witness nonzero at the point.
Its polynomial identity is needed only modulo the discrepancy ideal. -/
namespace Buchi.S11
noncomputable section
variable {k R L : Type} [Field k] [CommRing R] [Algebra k R] [Field L] {D : ℕ}

def momentRow (lam : Fin (D+1) → k) (V : ℕ → R) (r : ℕ) : R :=
  ∑ j, algebraMap k R (lam j) * V (r+j.val)

/-- The determinant test runs in the target field. The scalar map there
is injective even if the point evaluation itself has nontrivial kernel. -/
theorem moment_row_nonzero (atPoint : R →+* L) (lam : Fin (D+1) → k) (V : ℕ → R)
    (hlam : lam ≠ 0)
    (hdet : (Matrix.of (fun r j : Fin (D+1) => atPoint (V (r.val+j.val)))).det ≠ 0) :
    ∃ r : Fin (D+1), atPoint (momentRow lam V r.val) ≠ 0 := by
  by_contra! hz
  let ι := atPoint.comp (algebraMap k R)
  let M := Matrix.of (fun r j : Fin (D+1) => atPoint (V (r.val+j.val)))
  have hm : M.mulVec (fun j => ι (lam j)) = 0 := by
    funext r
    simpa only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, ι, RingHom.comp_apply,
      Pi.zero_apply, momentRow, map_sum, map_mul, mul_comm] using hz r
  have hzero := Matrix.eq_zero_of_mulVec_eq_zero hdet hm
  apply hlam
  funext j
  apply ι.injective
  exact (congrFun hzero j).trans (map_zero ι).symm

/-- Both the moment equations and the expansion along the shift may
hold only modulo the ideal of powered discrepancies. -/
theorem moment_row_mod_both (I : Ideal R) (lam : Fin (D+1) → k) (V W : ℕ → R)
    (r : ℕ) (U Y T C A : R)
    (hV : ∀ j : Fin (D+1), V (r+j.val) - (U * Y^(r+j.val) + T * W (r+j.val)) ∈ I)
    (hC : C - ((∑ j, algebraMap k R (lam j) * Y^j.val) + T*A) ∈ I) :
    momentRow lam V r - (U*Y^r*C + T*(momentRow lam W r - U*Y^r*A)) ∈ I := by
  have hrow : momentRow lam V r - (U*Y^r * (∑ j, algebraMap k R (lam j) * Y^j.val) +
      T * momentRow lam W r) ∈ I := by
    rw [momentRow, momentRow, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply I.sum_mem
    intro j _
    convert I.mul_mem_left (algebraMap k R (lam j)) (hV j) using 1
    rw [pow_add]
    ring
  convert I.sub_mem hrow (I.mul_mem_left (U*Y^r) hC) using 1
  ring

theorem moment_row_mod (I : Ideal R) (lam : Fin (D+1) → k) (V W : ℕ → R)
    (r : ℕ) (U Y T C A : R)
    (hV : ∀ j : Fin (D+1), V (r+j.val) - (U * Y^(r+j.val) + T * W (r+j.val)) ∈ I)
    (hC : C = (∑ j, algebraMap k R (lam j) * Y^j.val) + T*A) :
    momentRow lam V r - (U*Y^r*C + T*(momentRow lam W r - U*Y^r*A)) ∈ I :=
  moment_row_mod_both I lam V W r U Y T C A hV (by rw [hC, sub_self]; exact I.zero_mem)

#print axioms moment_row_nonzero
#print axioms moment_row_mod_both
#print axioms moment_row_mod
end
end Buchi.S11
