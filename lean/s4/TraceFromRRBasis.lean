import TraceFromRRCramer

open Matrix Module MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

/-- Select free coordinates on *any* subspace. The basis vectors extend
the coordinate unit vectors uniquely. -/
theorem freeBasis (V : Submodule K (J → K)) :
    ∃ (r : Fin (finrank K V) ↪ J) (b : Basis (Fin (finrank K V)) K V),
      (∀ t s, (b t).val (r s) = if s = t then 1 else 0) ∧
      ∀ x ∈ V, (∀ s, x (r s) = 0) → x = 0 := by
  classical
  let T := Fin (finrank K V)
  let e : (T → K) ≃ₗ[K] V := (Module.finBasis K V).equivFun.symm
  let f := V.subtype.comp e.toLinearMap
  let M := LinearMap.toMatrix' f
  have he (z) : M.mulVec z = (e z).val := LinearMap.toMatrix'_mulVec f z
  have hi : Function.Injective M.mulVec := by
    intro y z h
    rw [he,he] at h
    exact e.injective (Subtype.ext h)
  obtain ⟨r,hr⟩ := chooseMinor M hi
  let g : V →ₗ[K] T → K := LinearMap.pi (fun t => (LinearMap.proj (r t)).comp V.subtype)
  have hg : Function.Injective g := by
    intro y z h
    apply e.symm.injective
    apply Matrix.mulVec_injective_iff_isUnit.mpr hr
    funext t
    change M.mulVec (e.symm y) (r t) = M.mulVec (e.symm z) (r t)
    rw [he,he,e.apply_symm_apply,e.apply_symm_apply]
    exact congrFun h t
  let a := g.linearEquivOfInjective hg (by rw [finrank_pi,Fintype.card_fin])
  refine ⟨r,(Pi.basisFun K T).map a.symm,?_,?_⟩
  · intro t s
    change a (a.symm (Pi.basisFun K T t)) s = _
    rw [a.apply_symm_apply,Pi.basisFun_apply,Pi.single_apply]
  · intro x hx hz
    have hx' : g ⟨x,hx⟩ = g 0 := (funext hz).trans (map_zero g).symm
    exact congrArg Subtype.val (hg hx')

#print axioms freeBasis
end Buchi.S4.Window.NF.RR
