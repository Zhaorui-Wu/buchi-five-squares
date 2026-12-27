import SpecializeTraceNumerator

/-! Heights for triple products of polynomial matrices in the cubic seed. -/
open Polynomial NumberField Module MordellPlaneCurves.AbcStatement
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} [NumberField E] {n : ℕ} {l : ℝ}

def SeedFactor (M : Matrix (Fin n) (Fin n) (Polynomial E)) (l : ℝ) : Prop :=
  ∀ i j, (M i j).natDegree ≤ B^4 ∧
    ∀ r, absoluteLogHeight ((M i j).coeff r) ≤ (B:ℝ)^40*l

variable {M N G : Matrix (Fin n) (Fin n) (Polynomial E)}

theorem SeedFactor.control (h : SeedFactor M l)
    (hE : finrank ℚ E ≤ B) (hn : n ≤ B) (hl : 1 ≤ l) :
    ∃ d, ∀ i j, Controlled (M i j) d (B^4) ((B:ℝ)^48*l) := by
  let f := fun i : Fin n × Fin n × Fin (B^4+1) =>
    ((M i.1 i.2.1).coeff i.2.2.val:AA)
  have hs (i) : Small (f i) B ((B:ℝ)^40*l) :=
    ⟨E,‹_›,(M i.1 i.2.1).coeff i.2.2.val,rfl,hE,(h _ _).2 _⟩
  have hw : (Fintype.card (Fin n × Fin n × Fin (B^4+1)):ℝ) *
      ((B:ℝ) * ((B:ℝ)^40*l)) ≤ (B:ℝ)^48*l := by
    simp only [Fintype.card_prod,Fintype.card_fin,← mul_assoc _ _ l]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hl)
    exact_mod_cast (Nat.mul_le_mul_right (B*B^40)
      (Nat.mul_le_mul hn (Nat.mul_le_mul_right (B^4+1) hn))).trans
      (by decide +kernel : B*(B*(B^4+1))*(B*B^40) ≤ B^48)
  obtain ⟨d,hd⟩ := commonDenominator f hs (by positivity) hw
  refine ⟨d,fun i j => ⟨(h i j).1,fun r => ?_⟩⟩
  rw [coeff_map]
  by_cases hr : r ≤ B^4
  · exact hd (i,j,⟨r,Nat.lt_succ_of_le hr⟩)
  rw [coeff_eq_zero_of_natDegree_lt ((h i j).1.trans_lt (lt_of_not_ge hr)), map_zero]
  exact (hd (i,j,0)).zeroLike

theorem SeedFactor.triple (hM : SeedFactor M l) (hN : SeedFactor N l) (hG : SeedFactor G l)
    (hn : 0 < n) (hn' : n ≤ B) (hE : finrank ℚ E ≤ B) (hl : 1 ≤ l) (i j : Fin n) (r : ℕ) :
    absoluteLogHeight (((M*N*G) i j).coeff r) ≤ (B:ℝ)^49*l := by
  obtain ⟨d,hd⟩ := hM.control hE hn' hl
  obtain ⟨e,he⟩ := hN.control hE hn' hl
  obtain ⟨f,hf⟩ := hG.control hE hn' hl
  have h₁ (u : Fin n) := Controlled.sum hn _ (fun v => (hd i v).mul (he v u))
  have h₂ := Controlled.sum hn _ (fun u => (h₁ u).mul (hf u j))
  simp only [Matrix.mul_apply]
  refine (h₂.height r).trans ?_
  have ha : 2*(3*(B:ℝ)^48+(((B^4:ℕ):ℝ)+1)+(((B^4+B^4:ℕ):ℝ)+1)+2*B) ≤ (B:ℝ)^49 := by
    exact_mod_cast (by decide +kernel : 2*(3*B^48+(B^4+1)+(B^4+B^4+1)+2*B) ≤ B^49)
  have hb : (n:ℝ) ≤ (B:ℝ)*l :=
    (Nat.cast_le.mpr hn').trans (le_mul_of_one_le_right (by positivity) hl)
  linarith only [hb,mul_le_mul_of_nonneg_right ha (zero_le_one.trans hl),
    le_mul_of_one_le_right (show 0 ≤ (((B^4:ℕ):ℝ)+1)+(((B^4+B^4:ℕ):ℝ)+1) by positivity) hl]

#print axioms SeedFactor.triple
end Buchi.S4.Window.NF
