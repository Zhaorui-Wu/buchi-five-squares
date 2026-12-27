import Mathlib

open Polynomial
namespace Buchi.S9
noncomputable section
universe u

/-- Dominate the closed point t = 0 of the polynomial line. -/
theorem pole_over_embedding {F K : Type u} [Field F] [Field K]
    (e : F[X] →+* K) (he : Function.Injective e) :
    ∃ (V : ValuationSubring K) (_ : F →+* V) (t : V),
      t ≠ 0 ∧ t ∈ IsLocalRing.maximalIdeal V := by
  let q := RingEquiv.ofBijective e.rangeRestrict
    ⟨fun _ _ h => he (congrArg Subtype.val h), by
      rintro ⟨_,a,rfl⟩
      exact ⟨a,rfl⟩⟩
  let g := (evalRingHom (0 : F)).comp q.symm.toRingHom
  have hx : q X ∈ RingHom.ker g := by
    rw [RingHom.mem_ker]
    simp [g]
  obtain ⟨V,hv,hm⟩ := Ideal.image_subset_nonunits_valuationSubring
    (RingHom.ker g) (RingHom.ker_ne_top g)
  have hu : (q X).val ∈ V.nonunits := hm ⟨q X,hx,rfl⟩
  change (q X).val ∈ (V.nonunits : Set K) at hu
  rw [← ValuationSubring.image_maximalIdeal] at hu
  obtain ⟨t,ht,heq⟩ := hu
  refine ⟨V, (e.comp C).codRestrict V (fun x => hv ⟨C x,rfl⟩), t, ?_, ht⟩
  intro h
  have h' : q X = 0 := Subtype.ext (by rw [← heq,h]; rfl)
  exact X_ne_zero ((map_eq_zero_iff q q.injective).mp h')

theorem exists_pole (F : Type u) [Field F] :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K)
      (V : ValuationSubring K) (_ : F →+* V) (t : V),
      t ≠ 0 ∧ t ∈ IsLocalRing.maximalIdeal V := by
  let Q := FractionRing F[X]
  let K := AlgebraicClosure Q
  let e := (algebraMap Q K).comp (algebraMap F[X] Q)
  have he : Function.Injective e :=
    (algebraMap Q K).injective.comp (IsFractionRing.injective _ _)
  exact ⟨K,inferInstance,inferInstance,pole_over_embedding e he⟩

/-- Taking residues preserves independence for every family in the coefficient field. -/
theorem independent_residue {F L K J : Type*} [Field F] [Field L] [Field K]
    [Algebra L F] {A : J → F} (h : AlgebraicIndependent L A)
    (V : ValuationSubring K) (i : F →+* V) :
    let g := (IsLocalRing.residue V).comp i
    letI := (g.comp (algebraMap L F)).toAlgebra
    AlgebraicIndependent L (g ∘ A) := by
  intro g
  let _ := (g.comp (algebraMap L F)).toAlgebra
  exact h.map' (f := (⟨g,fun _ => rfl⟩ : F →ₐ[L] IsLocalRing.ResidueField V)) g.injective

/-- Realize the entries of a generic matrix in a rational function field. -/
theorem independent_entries (J L : Type u) [Field L] :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra L F) (A : J → F),
      AlgebraicIndependent L A := by
  let R := MvPolynomial J L
  let F := FractionRing R
  let f := IsScalarTower.toAlgHom L R F
  exact ⟨F,inferInstance,inferInstance,f ∘ MvPolynomial.X,
    (MvPolynomial.algebraicIndependent_X J L).map' (f := f) (IsFractionRing.injective R F)⟩

#print axioms independent_entries
#print axioms exists_pole
#print axioms independent_residue
end
end Buchi.S9
