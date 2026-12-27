import ContactWitness

open MvPolynomial
open Arithmetic.WittCoordinateVanishing.Buchi06

namespace Buchi.S6
noncomputable section

variable {k : Type} [Field k]

private def belowPart (w : (XY →₀ ℕ) → ℕ) (d : ℕ) (f : MvPolynomial XY k) :=
  ∑ a ∈ f.support, monomial a (if w a < d then f.coeff a else 0)

private theorem below_coeff (w : (XY →₀ ℕ) → ℕ) (d : ℕ) (f : MvPolynomial XY k)
    (a : XY →₀ ℕ) :
    (belowPart w d f).coeff a = if w a < d then f.coeff a else 0 := by
  classical
  rw [belowPart, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  by_cases h : a ∈ f.support
  · simp [h]
  · simp [h,notMem_support_iff.mp h]

/-- Keep exactly the coefficients below an integral order. This is a
projection into the same polynomial space, not a list with infinite tails. -/
def keepBelow (k : Type) [Field k] (w : (XY →₀ ℕ) → ℕ) (d : ℕ) :
    MvPolynomial XY k →ₗ[k] MvPolynomial XY k where
  toFun := belowPart w d
  map_add' f g := by
    ext a
    simp only [below_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    split <;> simp
  map_smul' c f := by
    ext a
    simp only [below_coeff, coeff_smul, RingHom.id_apply]
    split <;> simp

theorem keepBelow_coeff (w : (XY →₀ ℕ) → ℕ) (d : ℕ) (f : MvPolynomial XY k) (a : XY →₀ ℕ) :
    (keepBelow k w d f).coeff a = if w a < d then f.coeff a else 0 :=
  below_coeff ..

theorem keepBelow_zero (w : (XY →₀ ℕ) → ℕ) (d : ℕ) (f : MvPolynomial XY k) :
    keepBelow k w d f = 0 ↔ ∀ a ∈ f.support, d ≤ w a := by
  constructor
  · intro h a ha
    by_contra! ht
    have he := keepBelow_coeff w d f a
    rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ite_eq_left ht] at he
    exact mem_support_iff.mp ha he.symm
  · intro h
    ext a
    rw [keepBelow_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split
    · next ht => exact notMem_support_iff.mp (fun ha => (not_le.mpr ht) (h a ha))
    · rfl

theorem keepBelow_base (v : XY) (d : ℕ) (f : MvPolynomial XY k) :
    keepBelow k (fun a => a v) d f = 0 ↔ X v ^ d ∣ f := by
  have he : keepBelow k (fun a => a v) d f = f.modMonomial (Finsupp.single v d) := by
    ext a
    rw [keepBelow_coeff]
    split
    · next h => exact (coeff_modMonomial_of_not_le f
        (mt Finsupp.single_le_iff.mp (not_le.mpr h))).symm
    · next h => exact (coeff_modMonomial_of_le f
        (Finsupp.single_le_iff.mpr (le_of_not_gt h))).symm
  rw [he, X_pow_eq_monomial, monomial_one_dvd_iff_modMonomial_eq_zero]

end
end Buchi.S6
