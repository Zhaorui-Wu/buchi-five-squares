import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Ideal.Operations

namespace Buchi.Interpolation

/-- Local coordinate coefficient maps are onto independently at each point.
   An interpolant for arbitrary representatives makes the simultaneous map
   onto even on the bounded-degree subspace V. -/
theorem jetRank {k R Q T : Type} [Field k] [CommRing R] [Algebra k R]
    [Fintype Q] [Fintype T] (V : Submodule k R) [Module.Finite k V]
    (J : Q → Ideal R) (L : Q → R →ₗ[k] (T → k))
    (onto : ∀ q, Function.Surjective (L q))
    (vanish : ∀ q x, x ∈ J q → L q x = 0)
    (interp : ∀ a : Q → R, ∃ g ∈ V, ∀ q, a q - g ∈ J q) :
    Fintype.card Q * Fintype.card T ≤ Module.finrank k V := by
  classical
  let ev : V →ₗ[k] (Q × T → k) :=
    LinearMap.pi (fun i => (LinearMap.proj i.2).comp ((L i.1).comp V.subtype))
  have hs : Function.Surjective ev := by
    intro z
    choose a ha using fun q => onto q (fun t => z (q,t))
    obtain ⟨g,hg,h⟩ := interp a
    refine ⟨⟨g,hg⟩, ?_⟩
    funext i
    rcases i with ⟨q,t⟩
    have he := vanish q _ (h q)
    rw [map_sub, sub_eq_zero] at he
    change L q g t = _
    rw [← he, ha]
  simpa only [Module.finrank_pi, Fintype.card_prod] using
    LinearMap.finrank_le_finrank_of_surjective hs

#print axioms jetRank
end Buchi.Interpolation
