import SpecializeTraceGram
open Polynomial NumberField Module MordellPlaneCurves.AbcStatement
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} [NumberField E] {n : ℕ} {l : ℝ}

/-- The raw entries of the Riemann–Roch numerator in the power basis. -/
def NumeratorData (N : Fin n → Polynomial E) (l : ℝ) : Prop :=
  (∀ i, (N i).natDegree ≤ 4*B^2+8) ∧
  ∀ i j, j ≤ 4*B^2+8 → absoluteLogHeight ((N i).coeff j) ≤ (B:ℝ)^25*l

theorem numeratorControl (N : Fin n → Polynomial E)
    (hE : finrank ℚ E ≤ 24*B) (hn : n ≤ B) (hl : 1 ≤ l) (hN : NumeratorData N l) :
    ∃ d, ∀ i, Controlled (N i) d (B^3) ((B:ℝ)^31*l) := by
  let f := fun i : Fin n × Fin (4*B^2+8+1) => ((N i.1).coeff i.2.val:AA)
  have hs (i) : Small (f i) (24*B) ((B:ℝ)^25*l) :=
    ⟨E,‹_›,(N i.1).coeff i.2.val,rfl,hE,hN.2 _ _ (Nat.le_of_lt_succ i.2.isLt)⟩
  have hw : (Fintype.card (Fin n × Fin (4*B^2+8+1)):ℝ) *
      (((24*B:ℕ):ℝ) * ((B:ℝ)^25*l)) ≤ (B:ℝ)^31*l := by
    simp only [Fintype.card_prod,Fintype.card_fin,← mul_assoc _ _ l]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hl)
    exact_mod_cast (Nat.mul_le_mul_right (24*B*B^25)
      (Nat.mul_le_mul_right (4*B^2+8+1) hn)).trans
      (by decide +kernel : B*(4*B^2+8+1)*(24*B*B^25) ≤ B^31)
  obtain ⟨d,hd⟩ := commonDenominator f hs (by positivity) hw
  refine ⟨d,fun i => ⟨(hN.1 i).trans (by decide +kernel : 4*B^2+8 ≤ B^3),fun j => ?_⟩⟩
  rw [coeff_map]
  by_cases hj : j ≤ 4*B^2+8
  · exact hd (i,⟨j,Nat.lt_succ_of_le hj⟩)
  rw [coeff_eq_zero_of_natDegree_lt ((hN.1 i).trans_lt (lt_of_not_ge hj)),map_zero]
  exact (hd (i,0)).zeroLike

theorem numeratorEntry (p N : Fin n → Polynomial E)
    (hE : finrank ℚ E ≤ 24*B) (hn : n ≤ B) (hl : 1 ≤ l)
    (hp : ∀ i, Controlled (p i) 1 B ((B:ℝ)^2*l)) (hN : NumeratorData N l) (i j : Fin n) :
    (planeNumerator p N i j).natDegree ≤ B^4 ∧
    ∀ r, absoluteLogHeight ((planeNumerator p N i j).coeff r) ≤ (B:ℝ)^40*l := by
  obtain ⟨d,hd⟩ := numeratorControl N hE hn hl hN
  have h := Controlled.sum (Nat.zero_le i.val |>.trans_lt i.isLt) _
    (fun u => (hd u).mul (companionPower p hn hl hp u.val (by omega) i j))
  simp only [planeNumerator,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine ⟨h.1.trans (by decide +kernel : B^3+2*B*B ≤ B^4),fun r => (h.height r).trans ?_⟩
  have ha : 2*((B:ℝ)^31+(B:ℝ)^5+(((B^3:ℕ):ℝ)+1)+B) ≤ (B:ℝ)^40 := by
    exact_mod_cast (by decide +kernel : 2*(B^31+B^5+(B^3+1)+B) ≤ B^40)
  have hb : (n:ℝ) ≤ (B:ℝ)*l :=
    (Nat.cast_le.mpr hn).trans (le_mul_of_one_le_right (by positivity) hl)
  linarith only [hb,mul_le_mul_of_nonneg_right ha (zero_le_one.trans hl),
    le_mul_of_one_le_right (show 0 ≤ (((B^3:ℕ):ℝ)+1) by positivity) hl]

#print axioms numeratorEntry
end Buchi.S4.Window.NF
