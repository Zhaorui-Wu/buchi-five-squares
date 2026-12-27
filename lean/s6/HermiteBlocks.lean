import Mathlib

open Polynomial
namespace Buchi.S6

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

/-- The first r coefficients at c are zero exactly when the polynomial
is a multiple of (X-c)^r. Only the forward direction is needed. -/
theorem contact (c : K) (r : ℕ) (f : K[X])
    (h : ∀ j < r, (taylor c f).coeff j = 0) : (X - C c)^r ∣ f := by
  have ht : X^r ∣ taylor c f := X_pow_dvd_iff.mpr h
  have hd := map_dvd (taylorAlgHom (-c)) ht
  change taylor (-c) (X^r) ∣ taylor (-c) (taylor c f) at hd
  simpa [taylor_taylor, sub_eq_add_neg] using hd

theorem hermite (c : ι → K) (hc : Function.Injective c) (r : ι → ℕ)
    (f : K[X]) (hd : f.degree < (↑(∑ i, r i) : WithBot ℕ))
    (h : ∀ i, ∀ j < r i, (taylor (c i) f).coeff j = 0) : f = 0 := by
  have hprod : (∏ i, (X - C (c i)) ^ r i) ∣ f :=
    Fintype.prod_dvd_of_coprime
      (fun i j hij => (pairwise_coprime_X_sub_C hc hij).pow)
      (fun i => contact _ _ f (h i))
  by_contra hne
  have hle := natDegree_le_of_dvd hprod hne
  rw [natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at hle
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one] at hle
  rw [degree_eq_natDegree hne] at hd
  exact (not_lt_of_ge hle) (by exact_mod_cast hd)

/-- Restrict each block to its first min(capacity, total multiplicity)
columns. If this restricted map vanishes, its earliest nonzero block
would have all selected initial Taylor coefficients zero. -/
theorem blockRank {B E : Type} [Fintype B] [LinearOrder B]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (cap : B → ℕ) (r : B → ι → ℕ) (c : B → ι → K)
    (hc : ∀ b, Function.Injective (c b))
    (T : (∀ b, Fin (min (cap b) (∑ i, r b i)) → K) →ₗ[K] E)
    (diag : ∀ f, T f = 0 → ∀ b, (∀ a, a < b → f a = 0) →
       ∀ i, ∀ j < r b i, (taylor (c b i)
        ((degreeLTEquiv K _).symm (f b) : K[X])).coeff j = 0) :
    (∑ b, min (cap b) (∑ i, r b i)) ≤ Module.finrank K (LinearMap.range T) := by
  have inj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr ?_
    intro f hf
    funext b
    change f b = 0
    refine (wellFounded_lt (α := B)).induction (C := fun b => f b = 0) b ?_
    · intro b ih
      let v := (degreeLTEquiv K _).symm (f b)
      have hv : (v : K[X]) = 0 := by
        refine hermite (c b) (hc b) (r b) v ?_ (diag f hf b ih)
        exact lt_of_lt_of_le (mem_degreeLT.mp v.property) (by exact_mod_cast min_le_right _ _)
      exact (degreeLTEquiv K _).symm.injective (by rw [map_zero]; exact Subtype.ext hv)
  rw [LinearMap.finrank_range_of_inj inj, Module.finrank_pi_fintype]
  simp

#print axioms hermite
#print axioms blockRank
end Buchi.S6
