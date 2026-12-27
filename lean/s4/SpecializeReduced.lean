import SpecializeNumerator
import SpecializeQuotient
import SpecializeClear
open Polynomial NumberField Module MordellPlaneCurves.AbcStatement
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} [NumberField E] {n : ℕ} {l : ℝ}

omit [NumberField E] in
/-- Recover the quotient in the original coefficient field, not in the
algebraic closure used to construct the geometric multiplication basis. -/
theorem quotientDescent {A D : Polynomial E} {q : Polynomial AA}
    (hD : D ≠ 0) (he : A.map E.val.toRingHom = D.map E.val.toRingHom * q) :
    ∃ p : Polynomial E, A = D*p ∧ p.map E.val.toRingHom = q := by
  obtain ⟨p,hp⟩ := (Polynomial.map_dvd_map' E.val.toRingHom).mp
    (show D.map E.val.toRingHom ∣ A.map E.val.toRingHom from ⟨q,he⟩)
  refine ⟨p,hp,?_⟩
  rw [hp,Polynomial.map_mul] at he
  exact mul_left_cancel₀ (Polynomial.map_ne_zero hD) he

private theorem quotientBudget (hl : 1 ≤ l) :
    (B:ℝ)^53*l + (((B^5:ℕ):ℝ) + ((((B^5:ℕ):ℝ)+1) + (B:ℝ)^53*l)) +
      (B:ℝ)*((B:ℝ)^40*l) ≤ (B:ℝ)^60*l := by
  have hb : (B:ℝ)^53 + (((B^5:ℕ):ℝ) + ((((B^5:ℕ):ℝ)+1) + (B:ℝ)^53)) +
      (B:ℝ)*(B:ℝ)^40 ≤ (B:ℝ)^60 := by
    exact_mod_cast (by decide +kernel : B^53+(B^5+((B^5+1)+B^53))+B*B^40 ≤ B^60)
  linarith only [mul_le_mul_of_nonneg_right hb (zero_le_one.trans hl),
    le_mul_of_one_le_right (show 0 ≤ ((B^5:ℕ):ℝ) by positivity) hl,hl]

theorem reducedCoefficient (M : Matrix (Fin n) (Fin n) (Polynomial E))
    (hE : finrank ℚ E ≤ 24*B) (hn : n ≤ B) (hl : 1 ≤ l)
    (hk : ∀ i j, (M i j).natDegree ≤ B^4)
    (hc : ∀ i j r, r ≤ B^4 → absoluteLogHeight ((M i j).coeff r) ≤ (B:ℝ)^40*l)
    (Δ : Polynomial E) (hΔ : Δ ≠ 0)
    (hd : absoluteLogHeight Δ.leadingCoeff ≤ (B:ℝ)^40*l)
    (j : Fin n) (q : Polynomial AA)
    (he : (overAA M).charpoly.coeff j.val = (Δ.map E.val.toRingHom)^(n-j.val) * q) :
    q.natDegree ≤ B^5 ∧ ∀ i, Small (q.coeff i) (24*B) ((B:ℝ)^60*l) := by
  rw [overAA,Matrix.charpoly_map,coeff_map,← Polynomial.map_pow] at he
  have hN := pow_ne_zero (n-j.val) hΔ
  obtain ⟨p,hp,rfl⟩ := quotientDescent hN he
  have hk' := (degreeCharpoly M hk j).trans
    ((Nat.mul_le_mul_right (B^4) ((Nat.sub_le _ _).trans hn)).trans
      (by decide +kernel : B*B^4 ≤ B^5))
  obtain ⟨d,hD⟩ := numeratorHouse M hE hn hl hk hc j
  rw [hp] at hk' hD
  refine ⟨natDegree_map_le.trans (quotientDegree hN hk'),fun i => ?_⟩
  refine ⟨E,‹_›,p.coeff i,by rw [coeff_map]; rfl,hE,?_⟩
  apply (quotientHeight _ p hN hk' hD i).trans
  apply le_trans _ (quotientBudget hl)
  apply add_le_add le_rfl
  rw [leadingCoeff_pow]
  have hpw : absoluteLogHeight (Δ.leadingCoeff^(n-j.val)) =
      ((n-j.val:ℕ):ℝ) * absoluteLogHeight Δ.leadingCoeff := by
    rw [absoluteLogHeight,Height.logHeight₁_pow,mul_div_assoc]
    rfl
  rw [hpw]
  exact (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hn)) (by positivity))

#print axioms reducedCoefficient
end Buchi.S4.Window.NF
