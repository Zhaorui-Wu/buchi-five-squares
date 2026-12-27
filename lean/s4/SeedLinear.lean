import SeedEquation
import SeedCramer
import SeedProduct

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Window.NF Window.NF.RR NumberField Module Buchi.S3 MordellPlaneCurves.AbcStatement
local notation "PS" => PowerSeries AA
variable {E : IntermediateField ℚ AA} [NumberField E] {m : Mark AA D}
    {l : ℝ} {e : D →ₐ[AA] LaurentSeries AA} {r w : PS}

variable {K : IntermediateField ℚ AA} [NumberField K] {q : valuationSubringInProof AA D}
local notation "inc" => IntermediateField.inclusion

theorem short_of_matrices {n : ℕ} {X Y : D} (hg : genusImpl AA D = 1)
    (hX : PurePole q 2 X) (hY : PurePole q 3 Y) (p N₂ N₃ : Fin n → Polynomial E)
    (hn : 0 < n) (hn' : n ≤ B) (hE : finrank ℚ E ≤ B) (hl : 1 ≤ l)
    (hp : ∀ i, Controlled (p i) 1 B ((B:ℝ)^2*l))
    (h₂ : NumeratorData N₂ l) (h₃ : NumeratorData N₃ l)
    (hstep : ∀ c : Fin 6 → AA, Y^2 = ∑ i, c i • seedMonomials X Y i →
      ∀ j k t, (((seedV p N₂ N₃ j k).coeff t):AA) =
        ∑ i, c i * (((seedW p N₂ N₃ i j k).coeff t):AA))
    (hzero : ∀ c : Fin 6 → AA,
      (∀ j k t, 0 = ∑ i, c i * (((seedW p N₂ N₃ i j k).coeff t):AA)) →
      0 = ∑ i, c i • seedMonomials X Y i) :
    ShortEquation E X Y l := by
  obtain ⟨c,hc,he⟩ := seed_relation hg hX hY
  obtain ⟨hW,hV⟩ := seedProduct p N₂ N₃ hn hn' hE hl hp h₂ h₃
  let M (a : Fin n × Fin n × ℕ) (i : Fin 6) :=
    (seedW p N₂ N₃ i a.1 a.2.1).coeff a.2.2
  let y (a : Fin n × Fin n × ℕ) := (seedV p N₂ N₃ a.1 a.2.1).coeff a.2.2
  obtain ⟨v,hv,hw⟩ := seedCramer M y c hl
    (fun _ _ => hW _ _ _ _) (fun _ => hV _ _ _)
    (fun z hz => seed_kernel hX hY (hzero z (fun j k t => (hz (j,k,t)).symm)))
    (fun _ => hstep c he _ _ _)
  exact ⟨v,fun hz => hc (by rw [← hv 0,hz]; rfl),hw,by simp only [hv]; exact he⟩

#print axioms short_of_matrices
end
end Buchi.S4
