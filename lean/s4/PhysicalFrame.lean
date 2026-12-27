import PhysicalHouse

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Window.NF NumberField Module Buchi.S3 MordellPlaneCurves.AbcStatement
local notation "PS" => PowerSeries AA
variable {E : IntermediateField ℚ AA} [NumberField E] {m : Mark AA D}
    {l : ℝ} {e : D →ₐ[AA] LaurentSeries AA} {r w : PS}

/-- The input data of a split model. No condition on the size or
integrality of an affine specialization, or on the fields of the lifts. -/
structure SplitFrame (E : IntermediateField ℚ AA) [NumberField E] (P : Plane)
    (u v : D) (m : Mark AA D) (l : ℝ) (n : ℕ) where
  deg : finrank ℚ E ≤ 6*B
  a : 𝓞 E
  b : 𝓞 E
  ca : ((a:E):AA) = m.a
  cb : ((b:E):AA) = m.b
  ha : absoluteLogHeight (a:E) ≤ (B:ℝ)^n*l
  hb : absoluteLogHeight (b:E) ≤ (B:ℝ)^n*l
  gen : Set E
  spans : IntermediateField.adjoin ℚ gen = ⊤
  height : ∀ z ∈ gen, absoluteLogHeight z ≤ (B:ℝ)^75*l
  N : Fin (P.degreeOf 0) → Polynomial E
  valN : NumeratorData N l
  α : E
  β : E
  hα : absoluteLogHeight α ≤ (B:ℝ)^n*l
  hβ : absoluteLogHeight β ≤ (B:ℝ)^n*l
  valX : m.x = algebraMap AA D (α:AA) * RR.sectionValue (planeA P) (planeQ P) v u N +
    algebraMap AA D (β:AA)

def SplitFrame.enlarge (f : SplitFrame E P u v m l 69) (hl : 1 ≤ l) :
    SplitFrame E P u v m l 70 :=
  ⟨f.deg,f.a,f.b,f.ca,f.cb,smallRaise hl f.ha,smallRaise hl f.hb,
    f.gen,f.spans,f.height,f.N,f.valN,f.α,f.β,smallRaise hl f.hα,smallRaise hl f.hβ,f.valX⟩

def SplitFrame.swap (f : SplitFrame E P u v m l 69) (hl : 1 ≤ l) :
    SplitFrame E P u v m.swap l 70 :=
  ⟨f.deg,f.b,f.a,f.cb,f.ca,smallRaise hl f.hb,smallRaise hl f.ha,
    f.gen,f.spans,f.height,f.N,f.valN,f.α,f.β,smallRaise hl f.hα,smallRaise hl f.hβ,f.valX⟩

def SplitFrame.rotate (f : SplitFrame E P u v m l 69) (hl : 1 ≤ l) :
    SplitFrame E P u v m.rotate l 70 := by
  refine ⟨f.deg,f.b-f.a,-f.a,?_,?_,?_,?_,f.gen,f.spans,f.height,f.N,f.valN,
    f.α,f.β-(f.a:E),smallRaise hl f.hα,smallDiff hl f.hβ f.ha,?_⟩
  · change E.val (algebraMap (𝓞 E) E (f.b-f.a)) = m.b-m.a
    rw [map_sub,map_sub,← f.ca,← f.cb]; rfl
  · change E.val (algebraMap (𝓞 E) E (-f.a)) = -m.a
    rw [map_neg,map_neg,← f.ca]; rfl
  · change absoluteLogHeight (algebraMap (𝓞 E) E (f.b-f.a)) ≤ _
    rw [map_sub]; exact smallDiff hl f.hb f.ha
  · change absoluteLogHeight (algebraMap (𝓞 E) E (-f.a)) ≤ _
    rw [map_neg,absoluteLogHeight,Height.logHeight₁_neg]; exact smallRaise hl f.ha
  · simp only [Mark.rotate,f.valX,show ((f.β-(f.a:E):E):AA) = (f.β:AA) - ((f.a:E):AA) from map_sub E.val _ _,f.ca,map_sub,add_sub_assoc]

#print axioms SplitFrame.rotate
end
end Buchi.S4
