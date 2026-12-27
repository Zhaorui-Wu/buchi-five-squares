import ProjectLow

open MvPolynomial Buchi.S4.Window Buchi.S5 Buchi.S11.Source06 IntermediateField
namespace Buchi.S2
open ProjectChoice
noncomputable section
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {E : Type} [Field E] [CharZero E] {a : Fin 5 → E} {H : ℕ} {Y : Roots}

/-- If a list of boundary expansions is supplied later, one can reselect
a primitive generator with no loss in degree or coefficient height. -/
theorem CurveData.atBoundary {k P : Type} [Field k] [CharZero k] [Fintype P]
    (c : CurveData a Y H) (hh : tower 216 ≤ H)
    (mit : MordellPlaneCurves.Statement) (i : Fin 5) (hi : i = 0 ∨ i = 1)
    (hx : Transcendental ℤ (a i)) (hn : Fintype.card P ≤ 8*(16*M)) :
    let K := ℚ⟮a i⟯
    let D := adjoin K (Set.range a)
    let y := restrictCoords K a
    ∀ ρ : P → D →+* LaurentSeries k, (∀ p, minOrder (ρ p ∘ y) < 0) →
    ∃ (t : ℕ) (F : Plane), 1 ≤ t ∧ t ≤ U (16*M) ∧
      K⟮Z t y⟯ = ⊤ ∧ LowPlane a Y H i t F ∧
      BoundaryGood t (fun p => initial (ρ p ∘ y)) i ∧
      ∀ p, (ρ p (Z t y)).orderTop = minOrder (ρ p ∘ y) := by
  intro K D y ρ hρ
  obtain ⟨hfin,hd⟩ := c.degree i hi hx
  obtain ⟨t,ht,hu,hg,_,hb,ho⟩ := chooseLaurent y (restrictCoords_gen K a)
    ρ hρ i hd hn (le_refl (8*(16*M)))
  obtain ⟨F,hF⟩ := c.planes i hi t ht hu
  exact ⟨t,F,ht,hu,hg,hF.toLow hh mit,hb,ho⟩

/-- The remaining geometric case. All needed input hypotheses are visible.
It is not asserted that every such case has been eliminated. -/
def LowWindow : Prop :=
  ∃ (Y : Roots) (H : ℕ), RootBounds Y H ∧ ¬ NatConsecutive Y ∧ tower 216 ≤ H ∧
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (a : Fin 5 → E),
      CurveData a Y H ∧ ∃ i : Fin 5, (i = 0 ∨ i = 1) ∧ Transcendental ℤ (a i) ∧
      let K := ℚ⟮a i⟯
      ∃ (t : ℕ) (F : Plane), 1 ≤ t ∧ t ≤ U (16*M) ∧
        K⟮Z t (restrictCoords K a)⟯ = ⊤ ∧ LowPlane a Y H i t F

theorem reduce_to_low (hp : PrimeBudget) (mit : MordellPlaneCurves.Statement)
    {z : Fin 5 → ℤ} (hz : BuchiFive z) (hne : ¬ Consecutive z)
    (hbig : ¬ ∀ i, (z i).natAbs < tower 216) : LowWindow := by
  obtain ⟨Y,H,hY,hn,hh⟩ := orient_big hz hne hbig
  obtain ⟨E,field,char,a,c⟩ := large_curve hp hY hh
  refine ⟨Y,H,hY,hn,hh,E,field,char,a,c,?_⟩
  rcases c.nonconstant with h|h
  · exact ⟨0,Or.inl rfl,h,c.primitive hh mit 0 (Or.inl rfl) h⟩
  · exact ⟨1,Or.inr rfl,h,c.primitive hh mit 1 (Or.inr rfl) h⟩

theorem integer_height_of_low (hp : PrimeBudget) (mit : MordellPlaneCurves.Statement)
    (hlow : ¬ LowWindow) (z : Fin 5 → ℤ) (hz : BuchiFive z) (hne : ¬ Consecutive z) :
    ∀ i, (z i).natAbs < tower 216 :=
  Classical.byContradiction fun hbig => hlow (reduce_to_low hp mit hz hne hbig)

#print axioms CurveData.atBoundary
#print axioms integer_height_of_low
end
end Buchi.S2
