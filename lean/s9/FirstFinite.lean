import FirstRename
import FirstCurve
import FirstPlane
import BridgeGeneric

open Polynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing Arithmetic.WittCoordinateVanishing.Buchi06

namespace Buchi.S9
noncomputable section
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- Keep the connection to the actual witness G in the unreduced ring. -/
def CurveJets (c : k[X][X]) (G : (Slots k 21)[X]) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : CharP K p) (x v : K),
    (∀ f : k[X][X], eval₂RingHom (aeval x).toRingHom v f = 0 ↔ curveStar (p^21) c ∣ f) ∧
    IntermediateField.adjoin (IntermediateField.adjoin k ({x} : Set K))
      ({v} : Set K) = ⊤ ∧
    let Q := curveValue (aeval (R := k) x).toRingHom v (G.map (toVert k))
    Q ≠ 0 ∧ ExpCardCondition (slotWeight p) Q (100 * BuchiS8.R * p^21) ∧
      FiniteJets p x v Q

theorem curveJets_of_first (hp : BuchiS8.R ^ 22 < p)
    (F : k[X][X]) (hl : 0 < F.natDegree) (hu : F.natDegree < p)
    (G : (Slots k 21)[X])
    (hprime : Prime ((curveStar (p^21) (groundPower p 21 F)).map
      (MvPolynomial.C : k[X] →+* Slots k 21)))
    (hn : ¬ (curveStar (p^21) (groundPower p 21 F)).map MvPolynomial.C ∣ G)
    (hb : (pairScale k 21 p (MvPolynomial.C (expand _ (p^21) G))).natDegree ≤
      100 * BuchiS8.R * p^21) : CurveJets p (groundPower p 21 F) G := by
  obtain ⟨L,_,_,_,x,v,hker,hg⟩ := generic_curve (p := p) (P := p^21)
    (σ := Fin 21) (groundPower p 21 F) hprime
  refine ⟨L,inferInstance,inferInstance,inferInstance,x,v,hker,hg,?_⟩
  apply finite_of_lift p hp x v (groundPower p 21 F) hker hg
    (F.map MvPolynomial.C) (G.map (toVert k))
    (first_curve_derivative p F hl hu) (first_curve_expand p 21 F)
    (rename_ndvd vertIndex _ _ hn)
  rw [← map_expand]
  exact (vert_degree p _).trans hb

local notation "P₉" => p ^ 21
local notation "R₉" => BuchiS8.R

/-- Pass from the contracted low rows to a bounded lift and finite
    vertical jets. We only charge the selected multipliers, not their
    products with derivatives: 2RP + 2RP + (P-1)R ≤ 5RP. -/
theorem first_finite (hp : R₉ ^ 22 < p) (z : ℕ)
    (f : MvPolynomial (Increments 21) k)
    {ι : Type} (s : Finset ι) (α : ι → Increments 21 →₀ ℕ)
    (A : ι → (PairSlots k 21)[X])
    (F : k[X][X]) (hl : 0 < F.natDegree) (hf : Prime F)
    (df : ∀ i ∈ F.support, (F.coeff i).natDegree + i ≤ R₉)
    (hdeg : ∀ β ∈ f.support, Finsupp.weight (rawWt p) β ≤ 2 * R₉ * P₉)
    (hα : ∀ i ∈ s, wt p (α i) ≤ z * P₉)
    (hn : reduceRow (F.map MvPolynomial.C) (rowPoly p f s α A) ≠ 0)
    (hw : ∀ i, i ≠ 0 →
      (reduceRow (F.map MvPolynomial.C) (rowPoly p f s α A)).leadingCoeff.coeff i = 0)
    (ha : ∀ i ∈ s, (pairScale k 21 p ((A i).coeff
      (reduceRow (F.map MvPolynomial.C) (rowPoly p f s α A)).natDegree)).natDegree ≤
        2 * R₉ * P₉) :
    let c := groundPower p 21 F
    let H : (Slots k 21)[X] := (curveStar P₉ c).map MvPolynomial.C
    Prime H ∧ ∃ (G : (Slots k 21)[X]) (B W : PairSlots k 21), ¬ H ∣ G ∧
      MvPolynomial.C (expand _ P₉ G) = B + MvPolynomial.C (expand _ P₉ H) * W ∧
      (pairScale k 21 p (MvPolynomial.C (expand _ P₉ G))).natDegree ≤ 5 * R₉ * P₉ ∧
      B ∈ bounded (pairScale k 21 p)
        (derived (wittShift (Slots k 21) 21 p) (charged p f (z*P₉)) (P₉-1))
        ((P₉-1)*R₉ + 4 * R₉ * P₉) ∧
      (pairScale k 21 p W).natDegree ≤ 4 * R₉ * P₉ - (P₉-1) ∧
      CurveJets p c G := by
  have hu : F.natDegree < p :=
    ((Nat.le_add_left _ _).trans (df _ (natDegree_mem_support_of_nonzero hf.ne_zero))).trans_lt
      ((Nat.le_self_pow (by decide) _).trans_lt hp)
  have hA := first_vertical p f s α A 21 (2*R₉*P₉) (z*P₉) (4*R₉*P₉) R₉ _ _
    (prime_free 21 F hf) (first_curve_derivative p F hl hu) (first_curve_expand p 21 F)
    (plane_degree 21 p F _ df) hdeg hα hn hw
    (fun i hi => by
      have h := ha i hi
      rw [show 4 * R₉ * P₉ = 2 * R₉ * P₉ + 2 * R₉ * P₉ by ring]
      exact Nat.add_le_add h (Nat.sub_le _ _))
  obtain ⟨hprime,G,B,W,hg,he,hG,hB,hW⟩ := hA
  have h5 : (P₉-1)*R₉ + 4*R₉*P₉ - (P₉-1) ≤ 5*R₉*P₉ := by
    apply (Nat.sub_le _ _).trans
    calc
      _ ≤ P₉ * R₉ + 4*R₉*P₉ := Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
      _ = _ := by ring
  have h100 : 5 * R₉ * P₉ ≤ 100 * R₉ * P₉ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  exact ⟨hprime,G,B,W,hg,he,hG.trans h5,hB,hW,
    curveJets_of_first p hp F hl hu G hprime hg (hG.trans (h5.trans h100))⟩

#print axioms first_finite
end
end Buchi.S9
