import Mathlib

open Polynomial

namespace Buchi.S9
noncomputable section

variable {S : Type} [CommRing S]

/-- All shifted coefficients of the generators through order n. -/
def jets (τ : S →+* S[X]) (s : Set S) (n : ℕ) : Ideal S :=
  Ideal.span {r | ∃ f ∈ s, ∃ j ≤ n, (τ f).coeff j = r}

/-- Shift an entire ideal representation with any polynomial multiplier.
The upper order bound is needed on generators only. -/
theorem shiftIdeal (τ : S →+* S[X]) (s : Set S) (n : ℕ) {L : S}
    (h : L ∈ Ideal.span s) (A : S[X]) :
    (A * τ L).coeff n ∈ jets τ s n := by
  induction h using Submodule.span_induction generalizing A with
  | mem f hf =>
    rw [coeff_mul]
    apply Ideal.sum_mem
    intro ij hij
    apply Ideal.mul_mem_left
    apply Ideal.subset_span
    have hle := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    exact ⟨f, hf, ij.2, by omega, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, mul_add, coeff_add]
    exact Ideal.add_mem _ (hx A) (hy A)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, ← mul_assoc]
    exact hx _

variable {R : Type} [CommRing R]

abbrev Slots (R : Type) [CommRing R] (m : ℕ) := MvPolynomial (Fin m) R[X]

def coords (R : Type) [CommRing R] (m : ℕ) : ℕ → Slots R m
  | 0 => MvPolynomial.C X
  | j+1 => if h : j < m then MvPolynomial.X ⟨j,h⟩ else 0

variable (R) (m p : ℕ) [Fact p.Prime]

def shifted : WittVector p (Slots R m)[X] :=
  WittVector.mk p (fun i => C (coords R m i)) + WittVector.teichmuller p X

/-- Substitution for y and *all* positive slots, not ordinary addition on them. -/
def wittShift : Slots R m →+* (Slots R m)[X] :=
  MvPolynomial.eval₂Hom
    (Polynomial.eval₂RingHom (C.comp (MvPolynomial.C.comp C)) ((shifted R m p).coeff 0))
    (fun i => (shifted R m p).coeff (i.val + 1))

theorem shiftBase (f : R[X]) :
    wittShift R m p (MvPolynomial.C f) =
    (taylor (X : R[X]) (f.map C)).map MvPolynomial.C := by
  rw [wittShift, MvPolynomial.eval₂Hom_C, shifted, WittVector.add_coeff_zero,
    WittVector.coeff_mk, WittVector.teichmuller_coeff_zero]
  induction f using Polynomial.induction_on' with
  | add x y hx hy => simp only [map_add, Polynomial.map_add, hx, hy]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [coords, add_comm]

theorem shiftPositive (i : Fin m) :
    wittShift R m p (MvPolynomial.X i) = (shifted R m p).coeff (i.val+1) :=
  MvPolynomial.eval₂Hom_X' .. 

#print axioms shiftIdeal
#print axioms shiftBase
#print axioms shiftPositive
end
end Buchi.S9
