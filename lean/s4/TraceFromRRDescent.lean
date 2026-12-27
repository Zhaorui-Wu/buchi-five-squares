import TraceFromRRBasis
import TraceFromRRHeight

open Matrix Module MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {E K I J : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
  [IsGalois E K] [Fintype I] [Fintype J]

/-- The row space need not be defined over E entry by entry. Only the
solution space must be invariant under the automorphisms over E. -/
def Stable (E : Type) [Field E] [Algebra E K] (A : Matrix I J K) : Prop :=
  ∀ σ : K ≃ₐ[E] K, ∀ x : J → K, A.mulVec x = 0 → A.mulVec (σ ∘ x) = 0

abbrev solutions (A : Matrix I J K) := LinearMap.ker A.mulVecLin

/-- A basis over the splitting field, simultaneously represented by
vectors over E of bounded height. The degree of K cancels exactly. -/
theorem descendBasis (A : Matrix I J K) {H : ℝ} (hH : 0 ≤ H)
    (hA : ∀ i j, absoluteLogHeight (A i j) ≤ H) (hs : Stable E A) :
    ∃ (b : Basis (Fin (finrank K (solutions A))) K (solutions A))
        (u : Fin (finrank K (solutions A)) → J → E),
      (∀ t j, algebraMap E K (u t j) = (b t).val j) ∧
      ∀ t j, absoluteLogHeight (u t j) ≤ 2 * ((Fintype.card J : ℝ)^2 * (1 + H)) := by
  have : FiniteDimensional E K := Module.Finite.of_restrictScalars_finite ℚ E K
  obtain ⟨r,b,hr,hin⟩ := freeBasis (solutions A)
  have hx (t) : A.mulVec (b t).val = 0 := (b t).property
  have hg (t j) : (b t).val j ∈ Set.range (algebraMap E K) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have he : σ ∘ (b t).val = (b t).val := by
      apply sub_eq_zero.mp
      apply hin
      · change A.mulVec _ = 0
        rw [mulVec_sub,hs σ _ (hx t),hx,sub_self]
      · intro s
        rw [Pi.sub_apply,Function.comp_apply,hr]
        split <;> simp
    exact congrFun he j
  choose u hu using hg
  refine ⟨b,u,hu,fun t j => ?_⟩
  rw [← heightTransfer (K := K),hu]
  exact normalizedHeight A hH hA r hin _ (hx t) (fun s => by rw [hr]; split <;> simp) j

#print axioms descendBasis
end Buchi.S4.Window.NF.RR
