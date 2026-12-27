import ProjectionTop
open Polynomial IntermediateField
noncomputable section
namespace Buchi.S4
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def unshear (c : k) : k[X][X] →+* MvPolynomial (Fin 2) k :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C
    (MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 0)) (MvPolynomial.X 0)

def shearEquiv (c : k) : MvPolynomial (Fin 2) k ≃+* k[X][X] :=
  RingEquiv.ofRingHom (shear c) (unshear c) (by
    apply Polynomial.ringHom_ext
    · intro p
      change (((shear c).comp (unshear c)).comp C) p = C p
      apply DFunLike.congr_fun
      apply Polynomial.ringHom_ext
      · intro a
        simp [shear, unshear]
      · simp [shear, unshear]
    · simp [shear, unshear])
    (by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [shear, unshear]
      · intro i
        fin_cases i <;> simp [shear, unshear])

theorem shearIrreducible {p : MvPolynomial (Fin 2) k} (hp : Irreducible p) (c : k) :
    Irreducible (shear c p) :=
  (MulEquiv.irreducible_iff (shearEquiv c)).mpr hp

theorem shearRoot {x y : Ω} {p : MvPolynomial (Fin 2) k}
    (hp : MvPolynomial.aeval ![x,y] p = 0) (c : k) :
    (shear c p).eval₂ (aeval (y - algebraMap k Ω c * x)).toRingHom x = 0 := by
  have he : (eval₂RingHom (aeval (y - algebraMap k Ω c * x)).toRingHom x).comp
      (shear c) = (MvPolynomial.aeval ![x,y]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [shear]
    · intro i
      fin_cases i <;> simp [shear]
  exact (DFunLike.congr_fun he p).trans hp

theorem shearGeneration {x y : Ω} (hgen : k⟮x, y⟯ = ⊤) (c : k) :
    (k⟮y - algebraMap k Ω c * x⟯)⟮x⟯ = ⊤ := by
  let z := y - algebraMap k Ω c * x
  let S := (k⟮z⟯)⟮x⟯.restrictScalars k
  have hx : x ∈ S := mem_adjoin_simple_self k⟮z⟯ x
  have hz : z ∈ S := ((k⟮z⟯)⟮x⟯).algebraMap_mem (AdjoinSimple.gen k z)
  have hy : y ∈ S := by
    convert S.add_mem hz (S.mul_mem (S.algebraMap_mem c) hx) using 1
    exact (sub_add_cancel _ _).symm
  have hh : k⟮x,y⟯ ≤ S := by
    rw [adjoin_le_iff]
    rintro a (rfl | h)
    · exact hx
    · exact Set.mem_singleton_iff.mp h ▸ hy
  rw [hgen] at hh
  exact top_unique (fun w _ => hh (show w ∈ (⊤ : IntermediateField k Ω) from trivial))
#print axioms shearIrreducible
end Buchi.S4
