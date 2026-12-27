import BranchHitGen
import BranchHitPole
import BranchHitShear
import ProjectAbsolute

/-! Surjectivity onto the projective directions of the leading form.
A missing direction would allow a projection with full pole divisor and
hence full degree; the top coefficient in that direction cannot vanish. -/
open AlgebraicFunctionFields.V MordellPlaneCurves.Arithmetic.PlaneModel
open MvPolynomial IntermediateField Buchi.S3.Param Buchi.S4 Buchi.S5 Module
namespace Buchi.S2
open ProjectChoice Buchi.S4.Window
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {D : Type} [Field D] [CharZero D] [Algebra AA D]
    {E : Type} [Field E] [CharZero E] {a : Fin 5 → E} {Y : Roots} {H : ℕ}
    {b : Fin 5 → D} {T : Finset (valuationSubringInProof AA D)}
    {P : ↥T → FourBranch AA} {i : Fin 5} {t : ℕ} {F : Binary}

omit [CharZero D] in
private theorem no_axis_root {x y : D} {v : AA}
    (hi : Irreducible (map (algebraMap ℤ AA) F))
    (hr : aeval ![x,y] (map (algebraMap ℤ AA) F) = 0)
    (hg : AA⟮x,y⟯ = ⊤) (hv : v ≠ 0) (ht : Transcendental AA x)
    (hd : F.totalDegree = finrank AA⟮x⟯ D) :
    aeval ![0,v] (BoundaryFactors.top F) ≠ 0 := by
  let e : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hi' : Irreducible (map (algebraMap ℤ AA) (rename e F)) := by
    rw [map_rename]
    exact (MulEquiv.irreducible_iff (renameEquiv AA e)).mpr hi
  have hr' : aeval ![y,x] (map (algebraMap ℤ AA) (rename e F)) = 0 := by
    rw [map_rename,aeval_rename,show ![y,x] ∘ e = ![x,y] by funext j; fin_cases j <;> simp [e]]
    exact hr
  have hd' : (rename e F).totalDegree = F.totalDegree := totalDegree_renameEquiv e F
  have hg' : AA⟮y,x⟯ = ⊤ := by rw [Set.pair_comm]; exact hg
  have hp := full_direction (v := 0) hi' hr' hg' hv (by simpa using ht)
    (by
      rw [hd']
      exact (congrArg (fun z : D => finrank AA⟮z⟯ D = F.totalDegree)
        (show x - algebraMap AA D (0 / v) * y = x by simp)).mpr hd.symm)
  rw [BoundaryFactors.top,hd',← rename_homogeneousComponent,aeval_rename,
    show ![v,0] ∘ e = ![0,v] by funext j; fin_cases j <;> simp [e]] at hp
  exact hp

variable [submoduleInProof_4 AA D]

theorem BranchList.hits (h : BranchList b T P) (hh : tower 216 ≤ H)
    (he : ∀ G : MvPolynomial (Fin 5) ℚ, aeval a G = 0 ↔ aeval b G = 0)
    (hg : adjoin AA (Set.range b) = ⊤)
    (hw : ∀ p, boundaryRows P p i ≠ 0)
    (ht : Transcendental ℤ (a i))
    (hgen : let K := ℚ⟮a i⟯; K⟮Z t (restrictCoords K a)⟯ = ⊤)
    (hf : Projected a Y H i t F) :
    HitsProjection (BoundaryFactors.top F) (X 0) (X 1) (boundaryRows P) i t := by
  have htq : Transcendental ℚ (b i) := by
    rintro ⟨p,hp,hp'⟩
    apply ht
    apply (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr
    refine ⟨p,hp,?_⟩
    have he' := he (Polynomial.aeval (X i : MvPolynomial (Fin 5) ℚ) p)
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, aeval_X, aeval_X] at he'
    exact he'.mpr hp'
  have ht' := htq.extendScalars AA
  have hi := hf.absolute hh AA
  rw [MvPolynomial.map_map,show (algebraMap ℚ AA).comp (algebraMap ℤ ℚ) = algebraMap ℤ AA from
    Subsingleton.elim _ _] at hi
  have hr : aeval ![b i,Z t b] (map (algebraMap ℤ AA) F) = 0 := by
    rw [aeval_def,eval₂_map,← IsScalarTower.algebraMap_eq ℤ AA D]
    exact projected_generic he hf.generic
  have hpair := project_pair_transfer he hg hgen
  have hd := integralPlaneDegree ht' hi hr hpair (h.z_mem hw t)
  intro u v huv hz
  have hu : u ≠ 0 := by
    rintro rfl
    exact no_axis_root hi hr hpair (huv.resolve_left (not_not.mpr rfl)) ht' hd hz
  obtain ⟨q,hq⟩ : ∃ q, Z t (boundaryRows P q) = v/u * boundaryRows P q i := by
    by_contra! hm
    obtain ⟨htz,hdz⟩ := h.shear_rank hw ht' (v/u) hm
    exact full_direction (v:=v) hi hr hpair hu htz (hdz.trans hd.symm) hz
  refine ⟨q,u / boundaryRows P q i, div_ne_zero hu (hw q), ?_,?_⟩
  · simp [hw q]
  · rw [aeval_X,Matrix.cons_val_one,hq]
    have := hw q
    field_simp
    rfl

#print axioms BranchList.hits
end
end Buchi.S2
