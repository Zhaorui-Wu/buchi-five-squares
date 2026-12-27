import LatticeSplit

open Arithmetic.WittCoordinateVanishing.Buchi06
open Polynomial
open Buchi.S6.Lattice

namespace Buchi.S6
noncomputable section

variable (k : Type) [Field k]
local notation "Poly" => MvPolynomial XY k

/-- A column block has fixed positive exponents, a fixed exponent in the
first base slot, and a free polynomial in the second base slot. -/
def blockPoly (a : XY →₀ ℕ) (u : ℕ) (q : k[X]) : Poly :=
  MvPolynomial.monomial (a + Finsupp.single u0 u) 1 *
    Polynomial.aeval (MvPolynomial.X v0) q

theorem blockPoly_expand (a : XY →₀ ℕ) (u s : ℕ) (f : Fin s → k) :
    blockPoly k a u ((degreeLTEquiv k s).symm f : k[X]) =
      ∑ r : Fin s, MvPolynomial.monomial (fill a u r.val) (f r) := by
  change blockPoly k a u (∑ r : Fin s, Polynomial.monomial r.val (f r)) = _
  rw [blockPoly, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X_pow, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]
  rfl

variable (B : Type) [Fintype B] (a : B → XY →₀ ℕ) (u s : B → ℕ)

/-- Linear combination of all selected columns in either interpolation round. -/
def blockLin : (∀ b, Fin (s b) → k) →ₗ[k] Poly where
  toFun f := ∑ b, ∑ r : Fin (s b), MvPolynomial.monomial (fill (a b) (u b) r.val) (f b r)
  map_add' f g := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c f := by simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

theorem blockLin_mem (S : Set (XY →₀ ℕ))
    (h : ∀ b r, r < s b → fill (a b) (u b) r ∈ S)
    (f : ∀ b, Fin (s b) → k) :
    blockLin k B a u s f ∈ MvPolynomial.restrictSupport k S := by
  refine Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun r _ => ?_
  rw [MvPolynomial.monomial_mem_restrictSupport]
  exact Or.inl (h b _ r.isLt)

theorem blockLin_diag [LinearOrder B] (f : ∀ b, Fin (s b) → k) (b : B)
    (hb : ∀ c, c < b → f c = 0) (φ : Poly →ₗ[k] k)
    (hoff : ∀ c, b < c → ∀ q : k[X], φ (blockPoly k (a c) (u c) q) = 0) :
    φ (blockLin k B a u s f) =
      φ (blockPoly k (a b) (u b) ((degreeLTEquiv k _).symm (f b) : k[X])) := by
  classical
  change φ (∑ c, ∑ r : Fin (s c),
    MvPolynomial.monomial (fill (a c) (u c) r.val) (f c r)) = _
  rw [map_sum, Finset.sum_eq_single b, blockPoly_expand]
  · intro c _ hcb
    rcases lt_or_gt_of_ne hcb with h|h
    · simp [hb c h]
    · rw [← blockPoly_expand]
      exact hoff c h _
  · simp

end
end Buchi.S6
