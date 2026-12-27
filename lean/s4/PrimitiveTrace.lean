import TraceDescent
import PrimitiveChoice
open Module IntermediateField
namespace Buchi.S4

variable {k E Ω I G J : Type} [Field k] [Field E] [Field Ω]
  [Algebra ℚ k] [Algebra ℚ E] [Algebra k Ω] [Fintype G]

noncomputable def weightedTrace (b : Basis I ℚ E) (σ : G → E →ₐ[ℚ] k)
    (u : J → G → Ω) (p : J × I) : Ω :=
  ∑ g, σ g (b p.2) • u p.1 g

/-- Every subspace containing all weighted traces contains all the original
generators individually. The subspace need not be Galois-invariant. -/
theorem extractTrace (b : Basis I ℚ E) (σ : G → E →ₐ[ℚ] k)
    (hinj : Function.Injective σ) (u : J → G → Ω) (S : Submodule k Ω)
    (hs : ∀ p, weightedTrace b σ u p ∈ S) (j : J) (g : G) : u j g ∈ S := by
  by_contra h
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem h
  apply hf
  apply traceSeparates b σ hinj (fun t => f (u j t)) (fun _ => 0) _ g
  intro i
  have hzero : f (weightedTrace b σ u (j,i)) = 0 := hker (hs _)
  simpa [weightedTrace,map_sum,smul_eq_mul] using hzero

theorem traceGenerates (b : Basis I ℚ E) (σ : G → E →ₐ[ℚ] k)
    (hinj : Function.Injective σ) (u : J → G → Ω) (x : Ω) (e : G)
    (hg : adjoin k⟮x⟯ (Set.range fun j => u j e) = ⊤) :
    adjoin k⟮x⟯ (Set.range (weightedTrace b σ u)) = ⊤ := by
  let S := adjoin k⟮x⟯ (Set.range (weightedTrace b σ u))
  apply top_unique
  rw [← hg]
  apply adjoin_le_iff.mpr
  rintro _ ⟨j,rfl⟩
  exact extractTrace b σ hinj u ((S.restrictScalars k).toSubalgebra.toSubmodule)
    (fun p => subset_adjoin _ _ ⟨p,rfl⟩) j e

#print axioms traceGenerates
end Buchi.S4
