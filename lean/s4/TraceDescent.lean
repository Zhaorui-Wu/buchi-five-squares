import Mathlib

namespace Buchi.S4

/-- For two embeddings, let x,y be their values on the conjugates of one
generator. Equality on every weighted trace forces equality on the generator. -/
theorem traceSeparates {K L E G ι : Type} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] [Fintype G] (b : Module.Basis ι K L)
    (σ : G → (L →ₐ[K] E)) (inj : Function.Injective σ) (x y : G → E)
    (h : ∀ i, ∑ g, σ g (b i) * x g = ∑ g, σ g (b i) * y g) :
    ∀ g, x g = y g := by
  have hz : ∑ g, (x g - y g) • (σ g).toLinearMap = (0 : L →ₗ[K] E) := by
    apply b.ext
    intro i
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
      smul_eq_mul, sub_mul, Finset.sum_sub_distrib, LinearMap.zero_apply]
    simp only [mul_comm, sub_eq_zero] at *
    exact h i
  have li := (linearIndependent_algHom_toLinearMap K L E).comp σ inj
  intro g
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp li (fun j => x j - y j) hz g)

theorem invariantSum {G R : Type} [Group G] [Fintype G] [CommRing R]
    (ρ : G → R →+* R) (mul : ∀ s t z, ρ s (ρ t z) = ρ (s*t) z)
    (x : R) (s : G) : ρ s (∑ t, ρ t x) = ∑ t, ρ t x := by
  simp only [map_sum, mul]
  exact Equiv.sum_comp (Equiv.mulLeft s) (fun t => ρ t x)

#print axioms traceSeparates
#print axioms invariantSum
end Buchi.S4
