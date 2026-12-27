import BoxExtension
import PrimeExtension
import MakeChart
import ShiftBox

open Polynomial
namespace Buchi.S9
variable {k J : Type} [Field k] [IsAlgClosed k] (p : ℕ)
    [Fact p.Prime] [CharP k p] [PerfectRing k p]
local notation "P₉" => p ^ 21
local notation "R₉" => BuchiS8.R

/-- All of (9.2), (9.3) and the vertical jets are over the original k. -/
theorem generic_box_to_jets (hp : R₉ ^ 22 < p) (z : ℕ)
    (f : MvPolynomial (Increments 21) k)
    (F : k[X][X]) (hl : 0 < F.natDegree) (hf : Prime F)
    (df : ∀ i ∈ F.support, (F.coeff i).natDegree + i ≤ R₉)
    (hdeg : ∀ β ∈ f.support, Finsupp.weight (rawWt p) β ≤ 2 * R₉ * P₉)
    (H : BoxSlots k 21) (c : ℕ) (U : J → BoxSlots k 21) (u : J → ℕ)
    (α : J → Increments 21 →₀ ℕ)
    (hC : Prime H) (hc : MvPolynomial.IsWeightedHomogeneous (hWeight p) H c)
    (hCF : flattenPair k 21 H = MvPolynomial.C (F.map MvPolynomial.C))
    (hU : ∀ i, flattenPair k 21 (U i) = (pairShift k 21 p f).coeff (α i))
    (hα : ∀ i, wt p (α i) ≤ z * P₉)
    (ht : H ∈ MvPolynomial.supported k (retained 21))
    (hcR : c < R₉)
    (hu : ∀ j, MvPolynomial.IsWeightedHomogeneous (hWeight p) (U j) (u j))
    (K : Type) [Field K] [Infinite K] [Algebra k K] [CharP K p] [PerfectRing K p]
    (s : Reduction.System (firstLength p) (fun j => auxSide j * rawSide p j)
      (rawSide p) (hWeight p) (reserve9*P₉) (44*BuchiS8.A*P₉)
      (Ideal.span (Set.range (fun j => MvPolynomial.map (algebraMap k K) (U j)))))
    {τ L E J' : Type} [Field L] [Infinite L] [Field E] [Algebra E L] [Fintype J']
    {φ : BoxSlots K 21 →+* MvPolynomial τ L}
    (ch : Reduction.System.Chart (MvPolynomial.map (algebraMap k K) H) (retained 21) φ)
    {M : Option (Fin 21) × J' → L} {T : J' → MvPolynomial (Fin 21) E}
    (hM : AlgebraicIndependent E M) (hT : Ideal.span (Set.range T) = ⊤)
    {ρ : Fin 21 → τ} (hs : s.WittRows p φ M T ρ) :
    let C₀ := groundPower p 21 F
    let Cstar : (Slots k 21)[X] := (curveStar P₉ C₀).map MvPolynomial.C
    Prime Cstar ∧ ∃ (G : (Slots k 21)[X]) (B W : PairSlots k 21), ¬ Cstar ∣ G ∧
      MvPolynomial.C (expand _ P₉ G) = B + MvPolynomial.C (expand _ P₉ Cstar) * W ∧
      (pairScale k 21 p (MvPolynomial.C (expand _ P₉ G))).natDegree ≤ 5 * R₉ * P₉ ∧
      B ∈ bounded (pairScale k 21 p)
        (derived (wittShift (Slots k 21) 21 p) (charged p f (z*P₉)) (P₉-1))
        ((P₉-1)*R₉ + 4 * R₉ * P₉) ∧
      (pairScale k 21 p W).natDegree ≤ 4 * R₉ * P₉ - (P₉-1) ∧
      CurveJets p C₀ G := by
  obtain ⟨n,hw,hn⟩ := witness_via_extension K (fun n => n ≤ 2*R₉*P₉) hc ht hu
    (fun hd hsupp hv => box_first_witness p (by simp [Increments, Idx])
      (prime_extension K hC) hd hsupp hcR hv s ch hM hT hs)
  exact witness_finite p hp z f F hl hf df hdeg H c U u α n hC hc hCF hU hα hw hn

#print axioms generic_box_to_jets
end Buchi.S9
