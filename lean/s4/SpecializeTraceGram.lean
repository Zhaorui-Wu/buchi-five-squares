import SpecializeTraceGrowth
open Polynomial NumberField Module MordellPlaneCurves.AbcStatement
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} {n k d : ℕ} {l Y : ℝ}

theorem Controlled.height [NumberField E] {p : Polynomial E} (h : Controlled p d k Y)
    (i : ℕ) : absoluteLogHeight (p.coeff i) ≤ Y+Y :=
  (h.2 i).scalar E _ (by rw [coeff_map]; rfl)

theorem companionPower (p : Fin n → Polynomial E) (hn : n ≤ B) (hl : 1 ≤ l)
    (hp : ∀ i, Controlled (p i) 1 B ((B:ℝ)^2*l))
    (t : ℕ) (ht : t ≤ 2*B) (i j : Fin n) :
    Controlled (((planeCompanion p)^t) i j) 1 (2*B*B) ((B:ℝ)^5*l) := by
  apply (powerControl _ (companionControl p (by positivity) hp) t i j).mono
    (Nat.mul_le_mul_right _ ht)
  have ht' : (t:ℝ) ≤ 2*B := by exact_mod_cast ht
  have hn' : (n:ℝ) ≤ B := Nat.cast_le.mpr hn
  have h₀ : 2*(B:ℝ)*((B:ℝ)^2+((B:ℝ)+1)+B) ≤ (B:ℝ)^5 := by
    exact_mod_cast (by decide +kernel : 2*B*(B^2+(B+1)+B) ≤ B^5)
  apply le_trans _ (mul_le_mul_of_nonneg_right h₀ (zero_le_one.trans hl))
  rw [mul_assoc _ _ l,add_mul,add_mul]
  exact mul_le_mul ht' (add_le_add
    (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hl))
    (hn'.trans (le_mul_of_one_le_right (by positivity) hl))) (by positivity) (by positivity)

variable [NumberField E]

theorem gramEntry (p : Fin n → Polynomial E) (hn : n ≤ B) (hl : 1 ≤ l)
    (hp : ∀ i, Controlled (p i) 1 B ((B:ℝ)^2*l))
    (i j : Fin n) : TraceEntry (planeGram p i j) l := by
  have ht := companionPower p hn hl hp (i.val+j.val) (by omega)
  have h := Controlled.sum (Nat.zero_le i.val |>.trans_lt i.isLt) _
    (fun u => ht u u)
  simp only [planeGram,Matrix.of_apply,Matrix.trace,Matrix.diag_apply]
  refine ⟨h.1.trans (by decide +kernel : 2*B*B ≤ B^3),fun r _ => (h.height r).trans ?_⟩
  have ha : 2*((B:ℝ)^5+B) ≤ (B:ℝ)^30 := by
    exact_mod_cast (by decide +kernel : 2*(B^5+B) ≤ B^30)
  have hb : (n:ℝ) ≤ (B:ℝ)*l :=
    (Nat.cast_le.mpr hn).trans (le_mul_of_one_le_right (by positivity) hl)
  linarith only [hb,mul_le_mul_of_nonneg_right ha (zero_le_one.trans hl)]

theorem gramLeading (p : Fin n → Polynomial E)
    (hE : finrank ℚ E ≤ 24*B) (hn : n ≤ B) (hl : 1 ≤ l)
    (hp : ∀ i, Controlled (p i) 1 B ((B:ℝ)^2*l)) :
    absoluteLogHeight (planeGram p).det.leadingCoeff ≤ (B:ℝ)^40*l :=
  (traceDet (planeGram p) hE hn hl (gramEntry p hn hl hp)).2 _

#print axioms gramLeading
end Buchi.S4.Window.NF
