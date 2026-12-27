import SpecializeCoefficients
import SpecializeDenominator
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers

variable {l : ℝ} {n t : ℕ} {z : AA}

/-- A norm polynomial can have base degree up to B^5. -/
def Coefficients (p : Fin n → Polynomial AA) (l : ℝ) : Prop :=
  ∃ d, ∀ j i, i ≤ B^5 → House ((p j).coeff i) d ((B:ℝ)^72*l)

theorem smallCoefficients (p : Fin n → Polynomial AA) (hn : n ≤ B) (hl : 1 ≤ l)
    (hc : ∀ j i, i ≤ B^5 → Small ((p j).coeff i) (24*B) ((B:ℝ)^60*l)) :
    Coefficients p l := by
  let f : Fin n × Fin (B^5 + 1) → AA := fun i => (p i.1).coeff i.2.val
  have hw : (Fintype.card (Fin n × Fin (B^5+1)):ℝ) * (((24*B:ℕ):ℝ) * ((B:ℝ)^60*l))
      ≤ (B:ℝ)^72*l := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← mul_assoc _ _ l,← mul_assoc _ _ l]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hl)
    exact_mod_cast (Nat.mul_le_mul_right (24*B*B^60)
      (Nat.mul_le_mul_right (B^5+1) hn)).trans
      (by decide +kernel : B*(B^5+1)*(24*B*B^60) ≤ B^72)
  obtain ⟨d,hd⟩ := commonDenominator f
    (fun i => hc i.1 i.2.val (Nat.le_of_lt_succ i.2.isLt)) (by positivity) hw
  exact ⟨d,fun j i hi => hd (j,⟨i,Nat.lt_succ_of_le hi⟩)⟩

theorem smallConstant (hl : 1 ≤ l) (hz : Small z (24*B) ((B:ℝ)^70*l)) :
    ∃ d, House z d ((B:ℝ)^72*l) := by
  obtain ⟨d,hd⟩ := hz.house (by positivity)
  refine ⟨d,hd.mono ?_⟩
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hl)
  exact_mod_cast (by decide +kernel : 24*B*B^70 ≤ B^72)

theorem gridRoot (p : Fin n → Polynomial AA) (hn : n ≤ B) (hl : 1 ≤ l)
    (hk : ∀ j, (p j).natDegree ≤ B^5) (hc : Coefficients p l)
    (ht : t ≤ (32*B)^2) (he : z^n + ∑ j : Fin n, (p j).eval (t:AA) * z^j.val = 0) :
    ∃ d, House z d (2*((B:ℝ)^72*l)) := by
  obtain ⟨d,hd⟩ := hc
  refine ⟨d,(rootHouse p hk hd t he).mono ?_⟩
  have h : (n:ℝ) + (((B^5:ℕ):ℝ)+1) + ((B^5:ℕ):ℝ) * t ≤ (B:ℝ)^72 := by
    exact_mod_cast (Nat.add_le_add (Nat.add_le_add_right hn (B^5+1))
      (Nat.mul_le_mul_left (B^5) ht)).trans
      (by decide +kernel : B + (B^5+1) + B^5 * (32*B)^2 ≤ B^72)
  linarith only [h.trans (le_mul_of_one_le_right (by positivity) hl)]

theorem fitScalar {d : ℕ} {Y : ℝ} (hl : 1 ≤ l) (hz : House z d Y)
    (h : Y ≤ 4 * ((B:ℝ)^72*l) + 1) : scalarBound z ((B:ℝ)^73*l) := by
  have hc : 1 ≤ (B:ℝ)^72*l := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by exact_mod_cast (by decide +kernel : 1 ≤ B))) hl
  have ha : 10*(B:ℝ)^72 ≤ (B:ℝ)^73 := by
    exact_mod_cast (by decide +kernel : 10*B^72 ≤ B^73)
  intro E _ x hx
  apply (hz.scalar E x hx).trans
  linarith only [h,hc,mul_le_mul_of_nonneg_right ha (zero_le_one.trans hl)]

#print axioms smallCoefficients
#print axioms gridRoot
end Buchi.S4.Window.NF
