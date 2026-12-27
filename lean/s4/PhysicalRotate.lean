import PhysicalOrdinate

open IntermediateField AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4
noncomputable section

namespace Mark
variable {k D : Type} [Field k] [Field D] [Algebra k D] (m : Mark k D)

/-- Interchange the two nonzero split roots. -/
def swap : Mark k D where
  q := m.q
  x := m.x
  y := m.y
  a := m.b
  b := m.a
  ha := m.hb
  hb := m.ha
  hab := m.hab.symm
  cubic := by rw [m.cubic, mul_right_comm]
  pole := m.pole
  regular := m.regular

/-- Translate the root a to the origin and cycle the three split roots. -/
def rotate : Mark k D where
  q := m.q
  x := m.x - algebraMap k D m.a
  y := m.y
  a := m.b - m.a
  b := -m.a
  ha := sub_ne_zero.mpr m.hab.symm
  hb := neg_ne_zero.mpr m.ha
  hab := by
    intro h
    exact m.hb (by rw [sub_eq_iff_eq_add.mp h, neg_add_cancel])
  cubic := by
    rw [m.cubic,map_sub,map_neg]
    ring
  pole := by
    rw [shiftPole _ (show m.q.valuationIdentity m.x < 0 by rw [m.pole]; decide),m.pole]
  regular := fun p hp => regularShift p (m.regular p hp) m.a
end Mark

local notation "AA" => AlgebraicNumbers
variable {D : Type} [Field D] [Algebra AA D]
    {m : Mark AA D} {e : D →ₐ[AA] LaurentSeries AA} {r w : PowerSeries AA}
    {E : IntermediateField ℚ AA} {P : MvPolynomial (Fin 2) ℤ} {u v : D}

theorem MarkFormula.swap (hm : MarkFormula E P u v m) (hb : m.b ∈ E) :
    MarkFormula E P u v m.swap := ⟨hb,hm.2⟩

theorem MarkFormula.rotate (hm : MarkFormula E P u v m) (hb : m.b ∈ E) :
    MarkFormula E P u v m.rotate := by
  obtain ⟨ha,N,a,b,hx⟩ := hm
  refine ⟨sub_mem hb ha,N,a,b - ⟨m.a,ha⟩,?_⟩
  change m.x - algebraMap AA D m.a = _ + algebraMap AA D ((b:AA) - m.a)
  rw [hx, map_sub, add_sub_assoc]

theorem TwoRoots.physicalX_eq_coeff (ht : TwoRoots e m r w) :
    physicalX m r = (e m.x).coeff 0 := by
  obtain ⟨f,_,hf,_,hc,_,_⟩ := ht.physical_xy
  rw [← hc,← hf]
  change PowerSeries.constantCoeff f = (f : LaurentSeries AA).coeff (↑(0:ℕ))
  rw [LaurentSeries.coeff_coe_powerSeries,PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Select the split model before choosing any radical germs.  At the
origin use the cyclic translation, and at a interchange a and b. -/
theorem physical_rotate (e : D →ₐ[AA] LaurentSeries AA) (m : Mark AA D) :
    ∃ M : Mark AA D, (M = m ∨ M = m.swap ∨ M = m.rotate) ∧
      ∀ r w, TwoRoots e M r w → physicalX M r * (physicalX M r - M.a) ≠ 0 := by
  by_cases h0 : (e m.x).coeff 0 = 0
  · refine ⟨m.rotate,Or.inr (Or.inr rfl),fun r w ht => ?_⟩
    have h : physicalX m.rotate r = -m.a := by
      rw [ht.physicalX_eq_coeff]
      change (e (m.x - algebraMap AA D m.a)).coeff 0 = -m.a
      rw [map_sub,e.commutes,LaurentSeries.algebraMap_apply,HahnSeries.coeff_sub,h0]
      simp [HahnSeries.C]
    rw [h]
    exact mul_ne_zero (neg_ne_zero.mpr m.ha) (sub_ne_zero.mpr m.rotate.hab.symm)
  by_cases ha : (e m.x).coeff 0 = m.a
  · refine ⟨m.swap,Or.inr (Or.inl rfl),fun r w ht => ?_⟩
    rw [ht.physicalX_eq_coeff]
    exact mul_ne_zero h0 (sub_ne_zero.mpr (ha.symm ▸ m.hab : (e m.x).coeff 0 ≠ m.b))
  · refine ⟨m,Or.inl rfl,fun r w ht => ?_⟩
    rw [ht.physicalX_eq_coeff]
    exact mul_ne_zero h0 (sub_ne_zero.mpr ha)

#print axioms physical_rotate
#print axioms MarkFormula.rotate
end
end Buchi.S4
