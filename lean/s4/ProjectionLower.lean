import ProjectionField
import ProjectionChange
open Polynomial IntermediateField Module
noncomputable section
namespace Buchi.S4
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem projectionRankLe {x z : Ω} (hz : Transcendental k z)
    {p : k[X][X]} (hp : p ≠ 0)
    (hr : p.eval₂ (aeval z).toRingHom x = 0)
    (hgen : (k⟮z⟯)⟮x⟯ = ⊤) :
    finrank k⟮z⟯ Ω ≤ p.natDegree := by
  let φ : k[X] →+* k⟮z⟯ := (aeval (AdjoinSimple.gen k z)).toRingHom
  have he : (algebraMap k⟮z⟯ Ω).comp φ = (aeval z).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [φ, ← IsScalarTower.algebraMap_apply]
    · simp [φ]
  have hroot : aeval x (p.map φ) = 0 := by rw [aeval_def, eval₂_map, he, hr]
  have hφ : Function.Injective φ := by
    intro a b hab
    apply (transcendental_iff_injective.mp hz)
    change (aeval z).toRingHom a = (aeval z).toRingHom b
    rw [← he, RingHom.comp_apply, RingHom.comp_apply, hab]
  have hpn : p.map φ ≠ 0 := fun h => hp (Polynomial.map_injective φ hφ
    (h.trans (Polynomial.map_zero _).symm))
  have halg : IsAlgebraic k⟮z⟯ x := ⟨_, hpn, hroot⟩
  have hdeg := adjoin.finrank halg.isIntegral
  rw [hgen, IntermediateField.finrank_top'] at hdeg
  rw [hdeg]
  exact (natDegree_le_of_dvd (minpoly.dvd _ _ hroot) hpn).trans natDegree_map_le

/-- For a generating pair every nonzero relation has degree at least
the degree of the first coordinate; no irreducibility is necessary. -/
theorem relationDegreeLower {x y : Ω} (hx : Transcendental k x)
    {p : MvPolynomial (Fin 2) k} (hp : p ≠ 0)
    (hr : MvPolynomial.aeval ![x,y] p = 0)
    (hgen : k⟮x,y⟯ = ⊤) :
    finrank k⟮x⟯ Ω ≤ p.totalDegree := by
  let e : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let g := MvPolynomial.renameEquiv k e p
  have hi : g ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.renameEquiv k e).injective).mpr hp
  have he : MvPolynomial.aeval ![y,x] g = 0 := by
    rw [show g = MvPolynomial.rename e p from rfl, MvPolynomial.aeval_rename,
      show ![y,x] ∘ e = ![x,y] by funext j; fin_cases j <;> simp [e]]
    exact hr
  have h₁ := shearRoot he (0:k)
  have hg : k⟮y,x⟯ = ⊤ := by rw [Set.pair_comm]; exact hgen
  have h₂ := shearGeneration hg (0:k)
  simp only [map_zero, zero_mul, sub_zero] at h₁
  have h₃ : (k⟮x⟯)⟮y⟯ = ⊤ := (congrArg (fun z : Ω => (k⟮z⟯)⟮y⟯ = ⊤)
    (show x - algebraMap k Ω 0 * y = x by simp)).mp h₂
  have h : shear (0:k) g ≠ 0 := (map_ne_zero_iff _ (shearEquiv (0:k)).injective).mpr hi
  exact (projectionRankLe hx h h₁ h₃).trans
    ((shear_degree g 0).trans (MvPolynomial.totalDegree_renameEquiv e p).le)

#print axioms relationDegreeLower
end Buchi.S4
