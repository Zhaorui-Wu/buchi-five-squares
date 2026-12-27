import ReadyOfFree
import IndependentExtension
import ChargedEliminations
import FirstRawBox

open Polynomial
namespace Buchi.S9
noncomputable section

local notation "R₉" => BuchiS8.R
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [IsAlgClosed k] [CharP k p] [PerfectRing k p]
local notation "P₉" => p ^ 21

set_option maxHeartbeats 800000 in
theorem from_raw_first {J : Type} (hp : R₉ ^ 22 < p) (z : ℕ)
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
    (s : Reduction.System (firstRawLength p) (rawSide p)
      (rawSide p) (hWeight p) (reserve9*P₉) (44*BuchiS8.A*P₉)
      (Ideal.span (Set.range (fun j => MvPolynomial.map (algebraMap k K) (U j)))))
    {τ L E J' : Type} [Field L] [Infinite L] [Field E] [Algebra E L] [Fintype J']
    {φ : BoxSlots K 21 →+* MvPolynomial τ L}
    (ch : Reduction.System.Chart (MvPolynomial.map (algebraMap k K) H) (retained 21) φ)
    {M : Option (Fin 21) × J' → L} {T : J' → MvPolynomial (Fin 21) E}
    (hM : AlgebraicIndependent E M) (hT : Ideal.span (Set.range T) = ⊤)
    {ρ : Fin 21 → τ} (hs : s.WittRows p φ M T ρ)
    {o : Set (PairSlots k 21)} (B : k[X][X]) (hb : B ≠ 0)
    (db : ∀ i ∈ B.support, (B.coeff i).natDegree + i ≤ R₉)
    (hB : planeLift k p (curveStar P₉ B) ∈ bounded (pairScale k 21 p) o (R₉^24 * P₉))
    (lam : ℕ) (ho : ∀ g ∈ o, g ∈ paid p f (lam*P₉)) :
    OrdinaryRelation p (groundPower p 21 F)
      (charged p f (max (z+135) (lam+3)*P₉)) (R₉^27) := by
  have free : FreeCoefficients k p := fun D I _ _ => independent_extension k D I p
  have ready := ready_of_free p free _ (ground_curve p F hl hf).1 (ground_curve_deg p F df)
  exact charged_of_jets p z f F hl hf hdeg
    (raw_box_to_jets p hp z f F hl hf df hdeg H c U u α hC hc hCF hU hα ht hcR hu
      K s ch hM hT hs) ready B hb db hB lam ho

#print axioms from_raw_first
end
end Buchi.S9
