import Selectors
import Mathlib.LinearAlgebra.Lagrange

/-! §10.1. A single family of selectors for every weighted jet depth. -/
open Polynomial
namespace Buchi.Interpolation
variable {k R Q : Type} [Field k] [CommRing R] [Algebra k R]

/-- Remove the root power and normalize the remaining factor to take
value one at a. Pad to the same exponent deg g at every point. -/
private theorem normalized_cofactor (I : Ideal R) (x : R) (a : k) (g : k[X])
    (hg : g ≠ 0) (hi : aeval x g ∈ I) :
    ∃ b : R, (x - algebraMap k R a)^g.natDegree *
      (1 - (x - algebraMap k R a) * b) ∈ I := by
  obtain ⟨h,he,hh⟩ := g.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hg a
  have hd : g.rootMultiplicity a ≤ g.natDegree := by
    simpa [natDegree_pow] using natDegree_le_of_dvd (g.pow_rootMultiplicity_dvd a) hg
  have hv : h.eval a ≠ 0 := fun hz => hh (dvd_iff_isRoot.mpr hz)
  have hu : X - C a ∣ 1 - C (h.eval a)⁻¹ * h := by
    apply dvd_iff_isRoot.mpr
    simp [IsRoot, hv]
  obtain ⟨b,hb⟩ := hu
  have hmul : (X - C a)^g.natDegree * (1 - (X - C a) * b) =
      ((X - C a)^(g.natDegree - g.rootMultiplicity a) * C (h.eval a)⁻¹) * g := by
    rw [← hb, sub_sub_cancel]
    conv_rhs => rhs; rw [he]
    rw [mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel hd]
  refine ⟨aeval x b, ?_⟩
  have hm := I.mul_mem_left
    (aeval x ((X - C a)^(g.natDegree - g.rootMultiplicity a) * C (h.eval a)⁻¹)) hi
  rw [← map_mul, ← hmul] at hm
  simpa only [map_mul, map_pow, map_sub, map_one, aeval_X, aeval_C] using hm

/-- The nilpotence exponent may depend on both m and q. The selectors
themselves depend only on the nodes and the degree of the eliminant. -/
theorem fixed_selectors [Fintype Q] [DecidableEq Q]
    (I : Ideal R) (J : Q → ℕ → Ideal R) (x : R) (a : Q → k) (ha : Function.Injective a)
    (g : k[X]) (hg : g ≠ 0) (hi : aeval x g ∈ I)
    (hn : ∀ q m, ∃ n : ℕ, (x - algebraMap k R (a q))^n ∈ J q m) :
    ∃ E : Q → R, ∀ m q p, E p - (if p = q then 1 else 0) ∈ I ⊔ J q m := by
  let L := Lagrange.basis Finset.univ a
  refine ⟨fun p => selector g.natDegree (aeval x (L p)), ?_⟩
  intro m q p
  obtain ⟨b,hb⟩ := normalized_cofactor I x (a q) g hg hi
  refine separate I (J q m) p q _ b _ _ hb (hn q m) ?_
  have hl : X - C (a q) ∣ L p - (if p = q then 1 else 0) := by
    apply dvd_iff_isRoot.mpr
    by_cases h : p = q
    · subst p
      simp [IsRoot, L, Lagrange.eval_basis_self ha.injOn]
    · simp [IsRoot, L, h, Lagrange.eval_basis_of_ne h]
  simpa [apply_ite] using map_dvd (aeval x) hl

#print axioms fixed_selectors
end Buchi.Interpolation
