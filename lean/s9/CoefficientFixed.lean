import CoefficientShift
open Polynomial IntermediateField

namespace Buchi.S9
variable {K : Type*} [Field K]

/-- Any simple root is separable over the coefficient field, even when
    the polynomial has unrelated multiple roots elsewhere. -/
theorem separable_of_simple_root {F : Type*} [Field F] [Algebra F K]
    (v : K) (f : F[X]) (hf : aeval v f = 0) (hd : aeval v f.derivative ≠ 0) :
    IsSeparable F v := by
  have halg : IsAlgebraic F v := ⟨f, fun h => hd (by simp [h]), hf⟩
  apply (separable_iff_derivative_ne_zero (minpoly.irreducible halg.isIntegral)).mpr
  intro hz
  obtain ⟨g,hg⟩ := minpoly.dvd F v hf
  apply hd
  rw [hg, derivative_mul, hz, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]

private theorem power_adjoin {F : Type*} [Field F] [Algebra F K]
    (M : Subfield K) (y : K) (hy : y ∈ M) (hf : ∀ a : F, algebraMap F K a ∈ M)
    {u : K} (hu : u ∈ adjoin F ({y} : Set K)) : u ∈ M := by
  exact adjoin_induction F (motive := fun u _ => u ∈ M)
    (fun z hz => (Set.mem_singleton_iff.mp hz).symm ▸ hy) hf
    (fun _ _ _ _ => add_mem) (fun _ _ => inv_mem) (fun _ _ _ _ => mul_mem) hu

/-- If v is separable over k(x^P) with k perfect, v itself belongs to
    K^P. Thus the coefficient translation fixes v through order P−1. -/
theorem coefficient_fixed_power (k : Type*) [Field k] [Algebra k K]
    (p a : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p]
    (x v : K) (hv : IsSeparable (adjoin k ({x^(p^a)} : Set K)) v) :
    ∃ z : K, z^(p^a) = v := by
  let M := (iterateFrobenius K p a).fieldRange
  let S := adjoin k ({x^(p^a)} : Set K)
  have hs : ∀ c : S, algebraMap S K c ∈ M := by
    intro c
    change (c : K) ∈ M
    refine power_adjoin (F := k) M (x^(p^a)) ⟨x,rfl⟩ ?_ c.property
    intro z
    obtain ⟨b, hb⟩ := bijective_iterateFrobenius k p a |>.surjective z
    rw [← hb, iterateFrobenius_def, map_pow]
    exact ⟨_,rfl⟩
  have hu := mem_adjoin_simple_self S v
  rw [adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable S K hv p a] at hu
  exact power_adjoin (F := S) M (v^(p^a)) ⟨v,rfl⟩ hs hu

#print axioms coefficient_fixed_power
#print axioms separable_of_simple_root
end Buchi.S9
