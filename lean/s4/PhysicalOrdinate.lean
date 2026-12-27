import MarkRootField

open IntermediateField AlgebraicFunctionFields.V PowerSeries
open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S3
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers

variable {D : Type} [Field D] [Algebra AA D]
    {m : Mark AA D} {e : D →ₐ[AA] LaurentSeries AA} {r w : PowerSeries AA}
    {E : IntermediateField ℚ AA} {P : MvPolynomial (Fin 2) ℤ} {x z : ℤ} {u v : D}

def physicalX (m : Mark AA D) (r : PowerSeries AA) : AA :=
  constantCoeff r ^ 2 / m.a

def physicalY (e : D →ₐ[AA] LaurentSeries AA) (m : Mark AA D) : AA :=
  (e m.y).coeff 0

/-- The first square gives a regular abscissa. The monic equation for
the ordinate then forces it to be regular in the very same chart. -/
theorem TwoRoots.physical_xy (ht : TwoRoots e m r w) :
    ∃ f g : PowerSeries AA, HahnSeries.ofPowerSeries ℤ AA f = e m.x ∧
      HahnSeries.ofPowerSeries ℤ AA g = e m.y ∧ constantCoeff f = physicalX m r ∧
      constantCoeff g = physicalY e m ∧ g^2 = f * (f-C m.a) * (f-C m.b) := by
  let f := r ^ 2 * C (m.a⁻¹)
  let φ := HahnSeries.ofPowerSeries ℤ AA
  have hf : φ f = e m.x := by
    have hr := ht.1
    rw [Mark.first,map_mul,e.commutes,LaurentSeries.algebraMap_apply] at hr
    simp only [φ,f,map_mul,hr,HahnSeries.ofPowerSeries_C,map_inv₀]
    rw [mul_comm _ (e m.x),mul_assoc,mul_inv_cancel₀,mul_one]
    exact (map_ne_zero _).mpr m.ha
  have hs : φ (f * (f-C m.a) * (f-C m.b)) = e m.y ^ 2 := by
    rw [← map_pow, m.cubic,map_mul,map_mul,map_sub,map_sub,hf]
    simp only [φ,HahnSeries.ofPowerSeries_C,map_mul,map_sub,e.commutes,
      LaurentSeries.algebraMap_apply]
  have hi : IsIntegral (PowerSeries AA) (e m.y) := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [← hs]
    exact isIntegral_algebraMap
  obtain ⟨g,hg⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change φ g = e m.y at hg
  refine ⟨f,g,hf,hg,?_,?_,?_⟩
  · rw [physicalX,div_eq_mul_inv]
    simp [f]
  · rw [physicalY,← hg]
    change constantCoeff g = (g : LaurentSeries AA).coeff (↑(0:ℕ))
    rw [LaurentSeries.coeff_coe_powerSeries,coeff_zero_eq_constantCoeff_apply]
  · apply (show Function.Injective φ from HahnSeries.ofPowerSeries_injective)
    rw [map_pow,hg,hs]

theorem TwoRoots.physical_cubic (ht : TwoRoots e m r w) :
    physicalY e m ^ 2 = physicalX m r * (physicalX m r - m.a) * (physicalX m r - m.b) := by
  obtain ⟨f,g,_,_,hx,hy,h⟩ := ht.physical_xy
  simpa only [map_pow,map_mul,map_sub,hx,hy,constantCoeff_C] using congrArg constantCoeff h

theorem TwoRoots.physicalY_integral (ht : TwoRoots e m r w)
    (hx : IsIntegral ℤ (physicalX m r)) (ha : IsIntegral ℤ m.a) (hb : IsIntegral ℤ m.b) :
    IsIntegral ℤ (physicalY e m) := by
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [ht.physical_cubic]
  exact (hx.mul (hx.sub ha)).mul (hx.sub hb)

theorem MarkFormula.physicalX_mem [submoduleInProof_4 AA D] (hm : MarkFormula E P u v m)
    (he : PhysicalChart x z u v e) (ht : TwoRoots e m r w) :
    physicalX m r ∈ E := by
  have h := hm.first_coeff he ht.1 0
  rw [coeff_zero_eq_constantCoeff_apply,map_pow] at h
  exact div_mem h hm.1

theorem physicalY_mem
    (hy : ∀ σ : AA ≃ₐ[E] AA, conjugate (σ.restrictScalars ℚ) (e m.y) = e m.y) :
    physicalY e m ∈ E := by
  have h : physicalY e m ∈ Set.range (algebraMap E AA) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    exact congrArg (fun y : LaurentSeries AA => y.coeff 0) (hy σ)
  obtain ⟨a,ha⟩ := h
  rw [← ha]
  exact a.2

/-- A rational expression over E in the two plane generators is fixed,
even when a displayed denominator vanishes at the physical point. -/
theorem PhysicalChart.fixed_rational (he : PhysicalChart x z u v e) {f : D}
    (hf : letI : Algebra E D := ((algebraMap AA D).comp E.val.toRingHom).toAlgebra
          f ∈ E⟮u,v⟯) (σ : AA ≃ₐ[E] AA) :
    conjugate (σ.restrictScalars ℚ) (e f) = e f := by
  let _ : Algebra E D := ((algebraMap AA D).comp E.val.toRingHom).toAlgebra
  change f ∈ E⟮u,v⟯ at hf
  induction hf using IntermediateField.adjoin_induction with
  | mem a ha =>
    rcases Set.mem_insert_iff.mp ha with hu|hv
    · rw [hu,he.conjugate_u]
    · rw [Set.mem_singleton_iff.mp hv,he.conjugate_v]
  | algebraMap c =>
    have hc : (σ.restrictScalars ℚ) (algebraMap E AA c) = algebraMap E AA c := σ.commutes c
    rw [show algebraMap E D c = algebraMap AA D (algebraMap E AA c) by rfl,
      e.commutes,conjugate_const,hc]
  | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb]
  | mul _ _ _ _ ha hb => rw [map_mul,map_mul,ha,hb]
  | inv _ _ ha => rw [map_inv₀,map_inv₀,ha]

theorem MarkFormula.physical_point [submoduleInProof_4 AA D] (hm : MarkFormula E P u v m)
    (he : PhysicalChart x z u v e) (ht : TwoRoots e m r w) (hb : m.b ∈ E)
    (hy : ∀ σ : AA ≃ₐ[E] AA, conjugate (σ.restrictScalars ℚ) (e m.y) = e m.y) :
    ∃ X Y : E, (X:AA) = physicalX m r ∧ (Y:AA) = physicalY e m ∧
      Y^2 = X * (X - ⟨m.a,hm.1⟩) * (X - ⟨m.b,hb⟩) := by
  refine ⟨⟨_,hm.physicalX_mem he ht⟩,⟨_,physicalY_mem hy⟩,rfl,rfl,?_⟩
  apply Subtype.ext
  exact ht.physical_cubic

theorem MarkFormula.physical_point_integral [submoduleInProof_4 AA D]
    (hm : MarkFormula E P u v m) (he : PhysicalChart x z u v e)
    (ht : TwoRoots e m r w) (hb : m.b ∈ E)
    (hy : ∀ σ : AA ≃ₐ[E] AA, conjugate (σ.restrictScalars ℚ) (e m.y) = e m.y)
    (hi : IsIntegral ℤ (physicalX m r)) (ha' : IsIntegral ℤ m.a) (hb' : IsIntegral ℤ m.b) :
    ∃ X Y : E, (X:AA) = physicalX m r ∧ (Y:AA) = physicalY e m ∧
      Y^2 = X * (X - ⟨m.a,hm.1⟩) * (X - ⟨m.b,hb⟩) ∧ IsIntegral ℤ X ∧ IsIntegral ℤ Y := by
  obtain ⟨X,Y,hX,hY,hc⟩ := hm.physical_point he ht hb hy
  refine ⟨X,Y,hX,hY,hc,?_,?_⟩
  · apply (isIntegral_algebraMap_iff (R := ℤ) (A := E) (B := AA)).mp
    change IsIntegral ℤ (X:AA)
    rwa [hX]
  · apply (isIntegral_algebraMap_iff (R := ℤ) (A := E) (B := AA)).mp
    change IsIntegral ℤ (Y:AA)
    rw [hY]
    exact ht.physicalY_integral hi ha' hb'

#print axioms TwoRoots.physical_cubic
#print axioms TwoRoots.physicalY_integral
#print axioms PhysicalChart.fixed_rational
#print axioms MarkFormula.physical_point
#print axioms MarkFormula.physical_point_integral
end
end Buchi.S4
