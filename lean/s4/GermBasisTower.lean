import GermBasisHeight

/-! The two quadratic steps of TwoRadicals §4 followed by descent
from the normal closure of the field of the chosen point. -/

open NumberField Module IsDedekindDomain IntermediateField Buchi.S4.Window
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {A E K : Type} [Field A] [NumberField A] [Field E] [NumberField E]
  [Field K] [NumberField K]

def EvenQuadraticStep (A E : Type) [Field A] [NumberField A] [Field E] [Algebra A E]
    (W : ℝ) : Prop :=
  ∃ (b : 𝓞 A) (D : Ideal (𝓞 A)) (y : E),
    b ≠ 0 ∧ D ≠ ⊥ ∧
    (∀ p : HeightOneSpectrum (𝓞 A), ¬D ≤ p.asIdeal →
      Even (multiplicity p.asIdeal (Ideal.span {b}))) ∧
    Real.log (Ideal.absNorm D:ℝ) ≤ W ∧
    y^2 = algebraMap A E (b:A) ∧ IntermediateField.adjoin A {y} = ⊤

theorem SmallIntegralBasis.initial {S : Set A} (hs : IntermediateField.adjoin ℚ S = ⊤)
    {l : ℝ} (hl : 1 ≤ l) (hd : finrank ℚ A ≤ 24*B)
    (hh : ∀ x ∈ S, absoluteLogHeight x ≤ (B:ℝ)^75*l) :
    SmallIntegralBasis A ((B:ℝ)^80*l) := by
  have hl' := zero_le_one.trans hl
  have h : (finrank ℚ A:ℝ) ≤ (B:ℝ)^2 :=
    by exact_mod_cast hd.trans (by decide : 24*B ≤ B^2)
  have h' : ((finrank ℚ A - 1:ℕ):ℝ) ≤ (B:ℝ)^2 :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans h
  have h₂ : (2:ℝ) ≤ B := by exact_mod_cast (by decide : 2 ≤ B)
  apply (of_heights hs (by positivity) hh).mono
  calc
    _ ≤ (B:ℝ)^2 * (B * ((B:ℝ)^2 * ((B:ℝ)^75*l))) := by gcongr
    _ = _ := by ring

theorem SmallIntegralBasis.step [Algebra A E] {l : ℝ} {m : ℕ} (hl : 1 ≤ l)
    (hd : finrank ℚ A ≤ 24*B) (hm : 74 ≤ m)
    (h : SmallIntegralBasis A ((B:ℝ)^m*l))
    (hs : EvenQuadraticStep A E ((B:ℝ)^74*l)) :
    SmallIntegralBasis E ((B:ℝ)^(m+1)*l) := by
  obtain ⟨b,D,y,hb,hD,he,hn,hy,hg⟩ := hs
  have hl' := zero_le_one.trans hl
  apply (h.quadratic b hb D hD he (by positivity) (by positivity) hn y hy hg).mono
  have hb₀ : (4:ℝ) ≤ B := by exact_mod_cast (by decide : 4 ≤ B)
  have hb₁ : (1:ℝ) ≤ B := (by norm_num : (1:ℝ) ≤ 4).trans hb₀
  have hu : (B:ℝ)^74*l ≤ (B:ℝ)^m*l := by gcongr
  have hv : (finrank ℚ A:ℝ) + 2 ≤ (B:ℝ)^2 := by
    exact_mod_cast (Nat.add_le_add_right hd 2).trans (by decide : 24*B + 2 ≤ B^2)
  have hv' : (finrank ℚ A:ℝ) + 2 ≤ (B:ℝ)^74*l :=
    hv.trans ((pow_le_pow_right₀ hb₁ (by decide : 2 ≤ 74)).trans
      (le_mul_of_one_le_right (by positivity) hl))
  calc
    _ ≤ 4 * ((B:ℝ)^m*l) := by linarith only [hv',hu]
    _ ≤ (B:ℝ) * ((B:ℝ)^m*l) := by gcongr
    _ = _ := by rw [pow_succ',mul_assoc]

variable [Algebra A E] [Algebra E K]

private theorem rank_subfield (A E : Type) [Field A] [NumberField A]
    [Field E] [NumberField E] [Algebra A E] :
    finrank ℚ A ≤ finrank ℚ E :=
  LinearMap.finrank_le_finrank_of_injective
    (f := (IsScalarTower.toAlgHom ℚ A E).toLinearMap) (IsScalarTower.toAlgHom ℚ A E).injective

theorem SmallIntegralBasis.two_steps {S : Set A} (hs : IntermediateField.adjoin ℚ S = ⊤)
    {l : ℝ} (hl : 1 ≤ l) (hd : finrank ℚ K ≤ 24*B)
    (hh : ∀ x ∈ S, absoluteLogHeight x ≤ (B:ℝ)^75*l)
    (h₁ : EvenQuadraticStep A E ((B:ℝ)^74*l))
    (h₂ : EvenQuadraticStep E K ((B:ℝ)^74*l)) :
    SmallIntegralBasis K ((B:ℝ)^82*l) := by
  have hE := (rank_subfield E K).trans hd
  have hA := (rank_subfield A E).trans hE
  have h := initial hs hl hA hh
  have h' := step hl hA (by decide : 74 ≤ 80) h h₁
  exact step hl hE (by decide : 74 ≤ 81) h' h₂

theorem RadicalDescent.of_two_steps {T : Type} (w : T → PowerSeries AA)
    {S : Set A} (hs : IntermediateField.adjoin ℚ S = ⊤)
    {l : ℝ} (hl : 1 ≤ l) (hd : finrank ℚ K ≤ 24*B)
    (hh : ∀ x ∈ S, absoluteLogHeight x ≤ (B:ℝ)^75*l)
    (h₁ : EvenQuadraticStep A E ((B:ℝ)^74*l))
    (h₂ : EvenQuadraticStep E K ((B:ℝ)^74*l))
    (hc : ∀ j n, PowerSeries.coeff n (w j) ∈ normalClosure ℚ K AA)
    (hw : SeriesStable w) : RadicalDescent w l := by
  obtain ⟨I,_,e,he,hi⟩ := SmallIntegralBasis.two_steps hs hl hd hh h₁ h₂
  exact of_normalClosure w l K e (zero_le_one.trans hl) hd he hi hc hw

#print axioms RadicalDescent.of_two_steps
end
end Buchi.S4
