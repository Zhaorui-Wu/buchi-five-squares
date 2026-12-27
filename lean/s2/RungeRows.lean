import PlaceMain
import BranchHits

open AlgebraicFunctionFields.V MordellPlaneCurves.Arithmetic.PlaneModel
open MvPolynomial IntermediateField Buchi.S3.Param Buchi.S5 Buchi.S4 Buchi.S4.Window
open scoped Classical
namespace Buchi.S2
open ProjectChoice
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Gal" => AA ≃ₐ[ℚ] AA
variable {D : Type} [Field D] [CharZero D] [Algebra AA D] [submoduleInProof_4 AA D]
    {E : Type} [Field E] [CharZero E] {a : Fin 5 → E} {Y : Roots} {H : ℕ}
    {b : Fin 5 → D} {T : Finset (valuationSubringInProof AA D)}
    {P : ↥T → FourBranch AA}

/-- Only finite slopes x/Z are compared: the discarded direction Z=0
cannot occur in either of the two projections used below. -/
def RungeSlopes : Prop :=
  ∀ (F : Binary) (x z : ℤ) (H : ℕ), tower 216 ≤ H → Irreducible F →
    0 < F.degreeOf 0 → F.totalDegree ≤ B → 1 + coeffLogSup F ≤ L (Real.log H) →
    eval ![x,z] F = 0 → |x| ≤ z → (H:ℤ) ≤ z →
    ∀ u v w r : AA, v ≠ 0 → r ≠ 0 →
      aeval ![u,v] (BoundaryFactors.top F) = 0 →
      aeval ![w,r] (BoundaryFactors.top F) = 0 →
      ∃ σ : Gal, w/r = σ (u/v)

omit [CharZero D] [submoduleInProof_4 AA D] in
private lemma row_ap (p : BoundaryIndex P) :
    (∃ j, boundaryRows P p j ≠ 0) ∧
    ∀ j, boundaryRows P p j ^ 2 = boundaryRows P p 0 ^ 2 +
      j.val * (boundaryRows P p 1 ^ 2 - boundaryRows P p 0 ^ 2) := by
  have hl : FourBranch.Lift P (RingHom.id AA) (boundaryRows P p) p.val :=
    ⟨1,one_ne_zero,fun j => (one_mul _).symm⟩
  exact hl.boundary p.property

private lemma avoid_pair {m : ℕ} {p q : Fin 5 → AA} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ t, 1 ≤ t ∧ t ≤ U m ∧ Z t p ≠ 0 ∧ Z t q ≠ 0 := by
  have hh : (bad (U m) p ∪ bad (U m) q).card < (Finset.Icc 1 (U m)).card := by
    apply lt_of_le_of_lt (Finset.card_union_le _ _)
    apply lt_of_le_of_lt (Nat.add_le_add (bad_card _ _) (bad_card _ _))
    rw [Nat.card_Icc, U]
    omega
  obtain ⟨t,ht,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
  rw [Finset.mem_union,not_or] at hn
  exact ⟨t,(Finset.mem_Icc.mp ht).1,(Finset.mem_Icc.mp ht).2,
    fun h => hn.1 (mem_bad.mpr ⟨ht,hp,h⟩),fun h => hn.2 (mem_bad.mpr ⟨ht,hq,h⟩)⟩

omit [submoduleInProof_4 AA D] in
theorem BranchList.same_slope (h : BranchList b T P) (hr : RungeSlopes)
    (he : ∀ F : MvPolynomial (Fin 5) ℚ, aeval a F = 0 ↔ aeval b F = 0)
    (hY : RootBounds Y H) (hh : tower 216 ≤ H)
    {i : Fin 5} {t : ℕ} {F : Binary} (hf : Projected a Y H i t F)
    (q p : BoundaryIndex P) (hq : Z t (boundaryRows P q) ≠ 0)
    (hp : Z t (boundaryRows P p) ≠ 0) :
    ∃ σ : Gal, projectedPole (boundaryRows P p) i t = σ (projectedPole (boundaryRows P q) i t) := by
  have hx : |(Y i:ℤ)| ≤ (H:ℤ) := by simpa using hY.upper i
  exact hr F _ _ H hh hf.irr (hf.regular hh).1 hf.degree hf.height hf.actual
    (hx.trans hf.dominates) hf.dominates _ _ _ _ hq hp (h.root q he hf) (h.root p he hf)

omit [submoduleInProof_4 AA D] in
theorem BranchList.common_chart (h : BranchList b T P) (hr : RungeSlopes)
    (he : ∀ F : MvPolynomial (Fin 5) ℚ, aeval a F = 0 ↔ aeval b F = 0)
    (c : CurveRoom a Y H) (hY : RootBounds Y H) (hh : tower 216 ≤ H)
    (q : BoundaryIndex P) :
    ∃ i : Fin 5, (i = 0 ∨ i = 1) ∧ ∀ p, boundaryRows P p i ≠ 0 := by
  obtain ⟨hn,hy⟩ := row_ap q
  obtain ⟨i,hi,hi'⟩ := project_chart hn hy
  have hq : boundaryRows P q i ≠ 0 := hi' 1
  refine ⟨i,hi,fun p => ?_⟩
  obtain ⟨j,hj⟩ := (row_ap p).1
  obtain ⟨t,ht,hu,hz,hz'⟩ := avoid_pair (m := 16*M) (p := boundaryRows P q)
    (q := boundaryRows P p) (fun e => hq (congrFun e i)) (fun e => hj (congrFun e j))
  obtain ⟨F,hF⟩ := c.planes i hi t ht hu
  obtain ⟨σ,hσ⟩ := h.same_slope hr he hY hh hF q p hz hz'
  intro e
  exact (map_ne_zero σ).mpr (div_ne_zero hq hz) (hσ.symm.trans (by simp [projectedPole,e]))

theorem BranchList.galois (h : BranchList b T P) (hr : RungeSlopes)
    (he : ∀ F : MvPolynomial (Fin 5) ℚ, aeval a F = 0 ↔ aeval b F = 0)
    (hg : adjoin AA (Set.range b) = ⊤)
    (c : CurveRoom a Y H) (hY : RootBounds Y H) (hh : tower 216 ≤ H)
    (q : BoundaryIndex P) : GaloisRows P (boundaryRows P q) := by
  obtain ⟨i,hi,hw⟩ := h.common_chart hr he c hY hh q
  have hx : Transcendental ℤ (a i) :=
    fun ha => hw q (h.specialized he i (c.toCurveData.specialization_constant i ha) q)
  let K := ℚ⟮a i⟯
  obtain ⟨hfin,hbound⟩ := c.degree i hi hx
  obtain ⟨ht,hd'⟩ := h.pole_rank i hw (branch_positive b (c.branch_trans he))
  have hdeg : FourBranch.degree P ≤ ((8*(16*M) : ℕ) : ℤ) := by
    rw [h.totals.1,hd']
    exact_mod_cast (c.branch_rank he hg i hi ht).2
  have hc : Fintype.card (BoundaryIndex P) ≤ 8*(16*M) := by
    exact_mod_cast (branch_count P).trans hdeg
  have full : FullOrbit P (boundaryRows P q) := by
    apply BoundaryOrbit.full_of_hits (restrictCoords K a) (restrictCoords_gen K a) q hw hbound hc (le_refl (8*(16*M)))
    intro t hl hu gen good
    obtain ⟨F,hF⟩ := c.planes i hi t hl hu
    exact ⟨_,h.root q he hF,h.hits hh he hg hw hx gen hF⟩
  obtain ⟨t,hl,hu,gen,_,good⟩ := ProjectChoice.choose (restrictCoords K a)
    (restrictCoords_gen K a) (boundaryRows P) (fun p hp => hw p (congrFun hp i)) i
    hbound hc (le_refl (8*(16*M)))
  obtain ⟨F,hF⟩ := c.planes i hi t hl hu
  intro p hp
  let r : BoundaryIndex P := ⟨p,hp⟩
  obtain ⟨σ,hσ⟩ := h.same_slope hr he hY hh hF q r (good.nonzero _) (good.nonzero _)
  obtain ⟨p',hp',d,hd,e⟩ := full σ
  let s : BoundaryIndex P := ⟨p',hp'⟩
  have he' (j) : boundaryRows P s j = d * conjugates (boundaryRows P q) σ j := e j
  have eq : projectedPole (boundaryRows P r) i t = projectedPole (boundaryRows P s) i t := by
    rw [hσ,projectedPole,projectedPole,Z_scale t he',he',mul_div_mul_left _ _ hd,Z_conjugate,map_div₀]
    rfl
  have heq := good.slope r s (hw r) (hw s) (by simpa [projectedPole] using congrArg Inv.inv eq)
  refine ⟨σ, boundaryRows P r i / boundaryRows P s i * d,
    mul_ne_zero (div_ne_zero (hw r) (hw s)) hd, fun j => ?_⟩
  change boundaryRows P r j = _ * conjugates (boundaryRows P q) σ j
  rw [mul_assoc, ←he',div_mul_eq_mul_div,eq_div_iff (hw s),mul_comm (boundaryRows P r i)]
  exact (div_eq_div_iff (hw r) (hw s)).mp (heq j)

#print axioms BranchList.galois
end
end Buchi.S2
