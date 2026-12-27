import SpecializeTraceAction
import SpecializeDelta
open Polynomial NumberField Module MordellPlaneCurves.AbcStatement
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} [NumberField E] {n : ℕ} {l : ℝ}

/-- Polynomial trace-pairing input: the bound includes the twisted
pairing, and only coefficients up to the degree bound are needed. -/
def TraceEntry (p : Polynomial E) (l : ℝ) : Prop :=
  p.natDegree ≤ B^3 ∧ ∀ i, i ≤ B^3 → absoluteLogHeight (p.coeff i) ≤ (B:ℝ)^30*l

private theorem traceCommon (M : Matrix (Fin n) (Fin n) (Polynomial E))
    (hE : finrank ℚ E ≤ 24*B) (hn : n ≤ B) (hl : 1 ≤ l)
    (h : ∀ i j, TraceEntry (M i j) l) :
    ∃ d, ∀ i j, PolyHouse (overAA M i j) d ((B:ℝ)^37*l) := by
  let f := fun i : Fin n × Fin n × Fin (B^3+1) =>
    ((overAA M i.1 i.2.1).coeff i.2.2.val)
  have hs (i) : Small (f i) (24*B) ((B:ℝ)^30*l) := by
    refine ⟨E,‹_›,(M i.1 i.2.1).coeff i.2.2.val,?_,hE,
      (h _ _).2 _ (Nat.le_of_lt_succ i.2.2.isLt)⟩
    simp [f,overAA]
  have hbudget : (Fintype.card (Fin n × Fin n × Fin (B^3+1)):ℝ) *
      (((24*B:ℕ):ℝ) * ((B:ℝ)^30*l)) ≤ (B:ℝ)^37*l := by
    simp only [Fintype.card_prod,Fintype.card_fin,← mul_assoc _ _ l]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hl)
    exact_mod_cast (Nat.mul_le_mul_right (24*B*B^30)
      (Nat.mul_le_mul hn (Nat.mul_le_mul_right (B^3+1) hn))).trans
      (by decide +kernel : B*(B*(B^3+1))*(24*B*B^30) ≤ B^37)
  obtain ⟨d,hd⟩ := commonDenominator f hs (by positivity) hbudget
  refine ⟨d,fun i j t => ?_⟩
  by_cases ht : t ≤ B^3
  · exact hd (i,j,⟨t,Nat.lt_succ_of_le ht⟩)
  have hk : (overAA M i j).natDegree ≤ B^3 := natDegree_map_le.trans (h i j).1
  rw [coeff_eq_zero_of_natDegree_lt (hk.trans_lt (lt_of_not_ge ht))]
  exact (hd (i,j,0)).zeroLike

theorem traceDet (M : Matrix (Fin n) (Fin n) (Polynomial E))
    (hE : finrank ℚ E ≤ 24*B) (hn : n ≤ B) (hl : 1 ≤ l)
    (h : ∀ i j, TraceEntry (M i j) l) :
    M.det.natDegree ≤ B^4 ∧ ∀ t, absoluteLogHeight (M.det.coeff t) ≤ (B:ℝ)^40*l := by
  constructor
  · apply (degreeDet M (fun i j => (h i j).1)).trans
    rw [Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ hn).trans (by decide +kernel : B*B^3 ≤ B^4)
  intro t
  obtain ⟨d,hd⟩ := traceCommon M hE hn hl h
  have hk (i j) : (overAA M i j).natDegree ≤ B^3 := natDegree_map_le.trans (h i j).1
  have he : (M.det.coeff t : AA) = ((overAA M).det.coeff t) := by
    change _ = ((mapRingHom E.val.toRingHom).mapMatrix M).det.coeff t
    rw [← RingHom.map_det]
    simp
  apply ((detHouse (overAA M) hd hk t).scalar E _ he).trans
  rw [← two_mul,Fintype.card_fin]
  have hn' : (n:ℝ) ≤ B := Nat.cast_le.mpr hn
  have h₀ : 2 * ((B:ℝ)*((B:ℝ)^37+(((B^3:ℕ):ℝ)+1)) + (B:ℝ)*B) ≤ (B:ℝ)^40 := by
    exact_mod_cast (by decide +kernel : 2*(B*(B^37+(B^3+1))+B*B) ≤ B^40)
  have h₁ := mul_le_mul hn' (le_refl ((B:ℝ)^37*l+(((B^3:ℕ):ℝ)+1))) (by positivity) (by positivity)
  have h₂ := le_mul_of_one_le_right
    (show 0 ≤ (B:ℝ)*(((B^3:ℕ):ℝ)+1)+(B:ℝ)*B by positivity) hl
  linarith only [h₁,h₂,mul_le_mul hn' hn' (by positivity) (by positivity),
    mul_le_mul_of_nonneg_right h₀ (zero_le_one.trans hl)]

#print axioms traceDet
end Buchi.S4.Window.NF
