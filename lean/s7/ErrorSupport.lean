import Mathlib

open MvPolynomial
namespace Buchi.S7
noncomputable section

variable {V : Type} (R : Type) [CommRing R] (s : Set V)

open Classical in
def keepErrors : MvPolynomial V R →+* MvPolynomial V R :=
  eval₂Hom C fun v => if v ∈ s then X v else 0

@[simp] theorem keepErrors_C (x : R) :
    keepErrors R s (C x) = C x := by simp [keepErrors]

theorem keepErrors_X (v : V) (hv : v ∈ s) :
    keepErrors R s (X v) = X v := by simp [keepErrors,hv]

theorem kept_vars (z : MvPolynomial V R) :
    ↑(keepErrors R s z).vars ⊆ s := by
  classical
  apply mem_supported.mp
  induction z using MvPolynomial.induction_on with
  | C a =>
    rw [keepErrors_C]
    exact (supported R s).algebraMap_mem a
  | add f g hf hg =>
    rw [map_add]
    exact (supported R s).add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul]
    apply (supported R s).mul_mem hf
    by_cases hi : i ∈ s
    · rw [keepErrors_X R s i hi]
      exact Algebra.subset_adjoin (show (X i : MvPolynomial V R) ∈ X '' s from ⟨i,hi,rfl⟩)
    · rw [show keepErrors R s (X i) = 0 by simp [keepErrors,hi]]
      exact (supported R s).zero_mem

theorem fixed_vars (z : MvPolynomial V R) (he : keepErrors R s z = z) :
    ↑z.vars ⊆ s := by simpa only [he] using kept_vars R s z

#print axioms fixed_vars
end
end Buchi.S7
