import BranchIndex
import RRProject11
open AlgebraicFunctionFields.V Module IntermediateField
open scoped WithZero
noncomputable section
namespace Buchi.S4

variable {k F E : Type} [Field k] [IsAlgClosed k] [CharZero k]
  [Field F] [Algebra k F] [submoduleInProof_4 k F]
  [Field E] [Algebra k E] [submoduleInProof_4 k E]

omit [CharZero k] in
/-- A square root would have only one simple pole, contradicting ℓ(q)=1. -/
theorem solePoleNonsquare (q : valuationSubringInProof k F)
    (hg : genusImpl k F = 1) {f : F} (hp : q.valuationIdentity f = -2)
    (ho : ∀ P : valuationSubringInProof k F, P ≠ q → 0 ≤ P.valuationIdentity f)
    (a : F) : a ^ 2 ≠ f := by
  rintro rfl
  have ha : a ≠ 0 := by
    rintro rfl
    simp [valuationSubringInProof.valuationIdentity] at hp
  rw [pow_two, q.orderIdentity_2 ha ha] at hp
  have he : pImpl (0 : Dv k F) = pImpl (mvPolynomialEqAeval q) := by
    apply Submodule.eq_of_le_of_finrank_le
      (withZeroExpLeExpLe (Finsupp.single_nonneg.2 zero_le_one))
    have hdeg : (mvPolynomialEqAeval q).degree = 1 := Finsupp.degree_single _ _
    have hr := genusOneDimension _ hg (hdeg ▸ (by decide : (0:ℤ) < 1))
    change canonicalHeights_2 (mvPolynomialEqAeval q) ≤ canonicalHeights_2 (0 : Dv k F)
    rw [canonicalHeightsEqOne_2]
    omega
  have haa : a ∈ pImpl (mvPolynomialEqAeval q) := by
    rw [valuationIdentityIff_3 ha]
    intro P
    by_cases h : P = q
    · subst P
      rw [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne h]
      have := ho P h
      rw [pow_two, P.orderIdentity_2 ha ha] at this
      omega
  rw [← he, valuationIdentityIff_3 ha] at haa
  have := haa q
  rw [Finsupp.zero_apply] at this
  omega

omit [CharZero k] [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem oddNonsquare (P : valuationSubringInProof k F)
    {f : F} (hp : P.valuationIdentity f % 2 = 1) (a : F) : a ^ 2 ≠ f := by
  rintro rfl
  rw [← zpow_natCast, P.valuationIdentityIdentity] at hp
  omega

omit [CharZero k] [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem shiftPole (P : valuationSubringInProof k F)
    {x : F} (hp : P.valuationIdentity x < 0) (a : k) :
    P.valuationIdentity (x - algebraMap k F a) = P.valuationIdentity x := by
  have hx : 1 < P.1 x := not_le.mp (fun h => hp.not_ge ((P.vAddIffValuation _).mpr h))
  have ha := (P.vAddIffValuation (algebraMap k F a)).mp (P.algebraMapEqZero a).ge
  rw [valuationSubringInProof.valuationIdentity, P.1.map_sub_eq_of_lt_left (ha.trans_lt hx)]
  rfl

variable [Algebra F E] [IsScalarTower k F E]
  {X : Type} [Field X] [Algebra k X] [submoduleInProof_4 k X]
  [Algebra E X] [IsScalarTower k E X]

/-- A single generating radical above any odd place raises genus from ≥1. -/
theorem oddRadicalGenus (P : valuationSubringInProof k F)
    (hg : 1 ≤ genusImpl k F) {f : F} (hp : P.valuationIdentity f % 2 = 1)
    {u : E} (hu : u ^ 2 = algebraMap F E f) (hgen : F⟮u⟯ = ⊤) :
    2 ≤ genusImpl k E := by
  obtain ⟨A⟩ := radicalLayer (k := k) hu (oddNonsquare P hp) hgen
  exact oddGenus A hg P hp

/-- The two radicals in §4, over the geometric function field. A single
double pole of the abscissa suffices: no genus, ramification, nonsquare
or branch-data hypothesis on either extension is required. -/
theorem twoRadicalsGenus (q : valuationSubringInProof k F)
    (hg : genusImpl k F = 1) {x : F} (hp : q.valuationIdentity x = -2)
    (ho : ∀ P : valuationSubringInProof k F, P ≠ q → 0 ≤ P.valuationIdentity x)
    {a : k} (ha : a ≠ 0)
    {t : E} (ht : t ^ 2 = algebraMap F E (algebraMap k F a * x))
    (hgen : F⟮t⟯ = ⊤) {u : X}
    (hu : u ^ 2 = algebraMap E X (t - algebraMap k E a))
    (hgen' : E⟮u⟯ = ⊤) :
    2 ≤ genusImpl k X := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp [valuationSubringInProof.valuationIdentity] at hp
  have hval (P : valuationSubringInProof k F) :
      P.valuationIdentity (algebraMap k F a * x) = P.valuationIdentity x := by
    rw [P.orderIdentity_2 ((map_ne_zero _).mpr ha) hx, P.algebraMapEqZero, zero_add]
  have hq := (hval q).trans hp
  have hn := solePoleNonsquare q hg hq (fun P h => by rw [hval]; exact ho P h)
  obtain ⟨A⟩ := radicalLayer (k := k) ht hn hgen
  let m := inclusion k F E
  obtain ⟨Q, hQ⟩ := m.surjectiveFinrankBound_2 q
  have hi := evenIndex A Q (by rw [show (inclusion k F E).finrankBound Q = q from hQ, hq]; decide)
  have hv := Q.orderIdentity_2 A.nonzero A.nonzero
  rw [A.sq, EncPrimrecCondition.valuationIdentityEqComapDistinct, hi,
    show (inclusion k F E).finrankBound Q = q from hQ, hq] at hv
  have hlow := genusMonotone A hg.ge
  apply oddRadicalGenus Q (hg.ge.trans hlow) _ hu hgen'
  rw [shiftPole Q (by omega)]
  omega

#print axioms twoRadicalsGenus
end Buchi.S4
