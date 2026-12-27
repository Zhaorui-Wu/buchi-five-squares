import ProjectionField
import ProjectionChange
import SpecializePlane

open Polynomial IntermediateField Module
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4.Window.NF
noncomputable section

local notation "AA" => AlgebraicNumbers

private theorem shear_zero_degree {k : Type} [Field k] (P : MvPolynomial (Fin 2) k) :
    (shear (0:k) P).natDegree = P.degreeOf 0 := by
  let φ := (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingHom
  have h : shear (0:k) = (Polynomial.mapRingHom φ).comp
      (MvPolynomial.finSuccEquiv k 1).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [shear,φ,MvPolynomial.finSuccEquiv_apply]
    · intro i
      fin_cases i
      · simp [shear,φ,MvPolynomial.finSuccEquiv_X_zero]
      · simp [shear,φ]
        erw [MvPolynomial.finSuccEquiv_X_succ (j := (0:Fin 1)),map_C]
        simp
  rw [h, RingHom.comp_apply]
  change ((MvPolynomial.finSuccEquiv k 1 P).map φ).natDegree = _
  rw [natDegree_map_eq_of_injective (MvPolynomial.uniqueAlgEquiv k (Fin 1)).injective]
  exact MvPolynomial.natDegree_finSuccEquiv P

private theorem planeRankAux {k F : Type} [Field k] [Field F] [Algebra k F]
    (P : MvPolynomial (Fin 2) k) (x a : F) (hi : Irreducible P)
    (hr : MvPolynomial.aeval ![x,a] P = 0)
    (hg : k⟮a,x⟯ = ⊤) (ha : Transcendental k a) :
    0 < P.degreeOf 0 ∧ finrank k⟮a⟯ F = P.degreeOf 0 := by
  let p := shear (0:k) P
  let φ : k[X] →+* k⟮a⟯ := (aeval (AdjoinSimple.gen k a)).toRingHom
  have he : (algebraMap k⟮a⟯ F).comp φ = (aeval a).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [φ, ← IsScalarTower.algebraMap_apply]
    · simp [φ]
  have hφ : Function.Injective φ := by
    intro r s hrs
    apply (transcendental_iff_injective.mp ha)
    change (aeval a).toRingHom r = (aeval a).toRingHom s
    rw [← he, RingHom.comp_apply, RingHom.comp_apply, hrs]
  have hp : Irreducible p := shearIrreducible hi _
  have hn : p.map φ ≠ 0 := fun h => hp.ne_zero (Polynomial.map_injective φ hφ
    (h.trans (Polynomial.map_zero _).symm))
  have hd : (p.map φ).natDegree = p.natDegree := natDegree_map_eq_of_injective hφ _
  have hz : aeval x (p.map φ) = 0 := by
    rw [aeval_def, eval₂_map, he]
    simpa only [map_zero,zero_mul,sub_zero] using shearRoot hr (0:k)
  have hpos : p.natDegree ≠ 0 := by
    intro h
    have h₀ := eq_C_of_natDegree_eq_zero (hd.trans h)
    rw [h₀, aeval_C] at hz
    exact hn (h₀.trans (by rw [(map_eq_zero _).mp hz, map_zero]))
  have hmin := minpoly.eq_of_irreducible (projectionGauss ha hp hpos) hz
  have halg : IsAlgebraic k⟮a⟯ x := ⟨_,hn,hz⟩
  have hg' : k⟮a⟯⟮x⟯ = ⊤ := by
    apply restrictScalars_injective k
    rw [adjoin_simple_adjoin_simple, hg, restrictScalars_top]
  have hdeg := adjoin.finrank halg.isIntegral
  rw [hg', IntermediateField.finrank_top', ← hmin,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hn)), hd] at hdeg
  rw [← shear_zero_degree P]
  exact ⟨Nat.pos_of_ne_zero hpos,hdeg⟩

variable {F : Type} [Field F] [Algebra AA F]

theorem planeRank (P : MvPolynomial (Fin 2) ℤ) (x a : F)
    (hi : Irreducible (MvPolynomial.map (algebraMap ℤ AA) P))
    (hr : MvPolynomial.aeval ![x,a] P = 0)
    (hg : AA⟮a,x⟯ = ⊤) (ha : Transcendental AA a) :
    0 < P.degreeOf 0 ∧ finrank AA⟮a⟯ F = P.degreeOf 0 := by
  have hr' : MvPolynomial.aeval ![x,a] (MvPolynomial.map (algebraMap ℤ AA) P) = 0 := by
    change MvPolynomial.eval₂ (algebraMap AA F) ![x,a] _ = 0
    rw [MvPolynomial.eval₂_map,show (algebraMap AA F).comp (algebraMap ℤ AA) =
      algebraMap ℤ F from Subsingleton.elim _ _]
    exact hr
  have h := planeRankAux _ x a hi hr' hg ha
  have hinj : Function.Injective (algebraMap ℤ AA) := by
    intro i j he
    simpa using he
  simpa only [MvPolynomial.degreeOf_eq_sup, MvPolynomial.support_map_of_injective _ hinj] using h

theorem planeBasis {n : ℕ} (x a : F) (A : ℤ) (hA : A ≠ 0) (hg : AA⟮a,x⟯ = ⊤)
    (hn : 0 < n) (hd : finrank AA⟮a⟯ F = n) :
    ∃ v : Basis (Fin n) AA⟮a⟯ F, ∀ i, v i = ((A:F)*x)^i.val := by
  have : FiniteDimensional AA⟮a⟯ F := Module.finite_of_finrank_pos (hd.symm ▸ hn)
  have hs : AA⟮a⟯⟮(A:F)*x⟯ = ⊤ := by
    apply restrictScalars_injective AA
    rw [adjoin_simple_adjoin_simple, scaledGeneration hA hg, restrictScalars_top]
  let b := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral _) hs
  have he : b.dim = n := b.finrank.symm.trans hd
  refine ⟨b.basis.reindex (finCongr he), ?_⟩
  intro i
  rw [Basis.reindex_apply, PowerBasis.basis_eq_pow]
  simp [b]

#print axioms planeRank
#print axioms planeBasis
end
end Buchi.S4.Window.NF
