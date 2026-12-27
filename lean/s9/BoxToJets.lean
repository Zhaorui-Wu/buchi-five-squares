import WittRows
import WitnessFinite

open Polynomial
namespace Buchi.S9
open Reduction
noncomputable section

def rawSide (p : ℕ) (i : Fin 21) := p^(i.val+1)
def auxSide (i : Fin 21) := i.val + 2
def firstLength (p : ℕ) (i : Fin 21) :=
  (firstG * p^21) / (auxSide i * rawSide p i)

def secondLength (p : ℕ) (i : Fin 21) :=
  ((secondE+1) * p^21) / rawSide p i

theorem rawSide_dvd (p : ℕ) (i : Fin 21) : rawSide p i ∣ p^21 :=
  pow_dvd_pow _ i.isLt

variable {k J : Type} [Field k] [Infinite k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
local notation "P₉" => p ^ 21
local notation "R₉" => BuchiS8.R

theorem box_first_witness {σ : Type} [Fintype σ] (hσ : Fintype.card σ = 45)
    {H : MvPolynomial σ k} {w : σ → ℕ} {c : ℕ} {S : Set σ}
    {U : J → MvPolynomial σ k} {u : J → ℕ}
    (hC : Prime H) (hc : MvPolynomial.IsWeightedHomogeneous w H c)
    (ht : H ∈ MvPolynomial.supported k S) (hcR : c < R₉)
    (hu : ∀ j, MvPolynomial.IsWeightedHomogeneous w (U j) (u j))
    (s : Reduction.System (firstLength p) (fun j => auxSide j * rawSide p j) (rawSide p)
      w (reserve9*P₉) (44*BuchiS8.A*P₉) (Ideal.span (Set.range U)))
    {τ L E J' : Type} [Field L] [Infinite L] [Field E] [Algebra E L] [Fintype J']
    {φ : MvPolynomial σ k →+* MvPolynomial τ L}
    (ch : Reduction.System.Chart H S φ)
    {M : Option (Fin 21) × J' → L} {T : J' → MvPolynomial (Fin 21) E}
    (hM : AlgebraicIndependent E M) (hT : Ideal.span (Set.range T) = ⊤)
    {ρ : Fin 21 → τ} (hs : s.WittRows p φ M T ρ) :
    ∃ n, Witness w S H c U u n ∧ n ≤ 2*R₉*P₉ := by
  have hp' : p.Prime := Fact.out
  have hD (j : Fin 21) : firstLength p j * (auxSide j * rawSide p j) = firstG * P₉ :=
    (Nat.mul_comm ..).trans (first_side j (rawSide_dvd p j))
  have hg : 0 < firstG * P₉ := Nat.mul_pos
    (Nat.zero_lt_of_lt firstG_spec.1) (pow_pos hp'.pos _)
  exact Reduction.first p s hC hc ht hu
    hσ (Fintype.card_fin _) hcR
    (pow_pos hp'.pos 21) (fun j => by unfold rawSide; exact pow_pos hp'.pos _)
    (fun j => by unfold auxSide; omega)
    (fun j => first_side j (rawSide_dvd p j))
    (s.scalar_of_presentation ch hM hT _
      (fun j => Nat.pos_of_mul_pos_right ((hD j).symm ▸ hg)) hD
      (s.of_witt_rows p auxSide (by intro i j h; exact Nat.add_le_add_right h _)
        (fun j => Nat.succ_pos _) (fun _ => rfl) hs))

/-- First box with the actual charge cutoff and auxiliary division weights.
    After changing coefficients at the generic point, the only deformation
    data are the two evaluation identities and lower-weight shift, a unit
    family, and an independent matrix. No zero avoidance is assumed. -/
theorem box_to_jets (hp : R₉ ^ 22 < p) (z : ℕ)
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
    (s : Reduction.System (firstLength p) (fun j => auxSide j * rawSide p j)
      (rawSide p) (hWeight p) (reserve9*P₉) (44*BuchiS8.A*P₉)
      (Ideal.span (Set.range U)))
    {τ L E J' : Type} [Field L] [Infinite L] [Field E] [Algebra E L] [Fintype J']
    {φ : BoxSlots k 21 →+* MvPolynomial τ L}
    (ch : Reduction.System.Chart H (retained 21) φ)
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
  obtain ⟨n,hw,hn⟩ := box_first_witness p (by simp [Increments, Idx])
    hC hc ht hcR hu s ch hM hT hs
  exact witness_finite p hp z f F hl hf df hdeg H c U u α n hC hc hCF hU hα hw hn

private theorem pos_factor (n m : ℕ) (h : 0 < m) : 0 < (n + 1) * m :=
  Nat.mul_pos (Nat.succ_pos n) h

/-- The second box has no auxiliary charge; here the curve has degree at most RP. -/
theorem box_second_witness {σ : Type} [Fintype σ] (hσ : Fintype.card σ = 24)
    {H : MvPolynomial σ k} {w : σ → ℕ} {c : ℕ} {S : Set σ}
    {U : J → MvPolynomial σ k} {u : J → ℕ}
    (hC : Prime H) (hc : MvPolynomial.IsWeightedHomogeneous w H c)
    (ht : H ∈ MvPolynomial.supported k S) (hcR : c ≤ R₉*P₉)
    (hu : ∀ j, MvPolynomial.IsWeightedHomogeneous w (U j) (u j))
    (s : Reduction.System (secondLength p) (rawSide p) (rawSide p)
      w P₉ (secondE*P₉) (Ideal.span (Set.range U)))
    {τ L E J' : Type} [Field L] [Infinite L] [Field E] [Algebra E L] [Fintype J']
    {φ : MvPolynomial σ k →+* MvPolynomial τ L}
    (ch : Reduction.System.Chart H S φ)
    {M : Option (Fin 21) × J' → L} {T : J' → MvPolynomial (Fin 21) E}
    (hM : AlgebraicIndependent E M) (hT : Ideal.span (Set.range T) = ⊤)
    {ρ : Fin 21 → τ} (hs : s.WittRows p φ M T ρ) :
    ∃ n, Witness w S H c U u n ∧ n < R₉^23 * P₉ := by
  have hp' : p.Prime := Fact.out
  have hD (j : Fin 21) : secondLength p j * rawSide p j = (secondE + 1) * P₉ :=
    (Nat.mul_comm ..).trans (second_side (rawSide_dvd p j))
  have hg : 0 < (secondE + 1) * P₉ := pos_factor secondE P₉ (pow_pos hp'.pos 21)
  exact Reduction.second p s hC hc ht hu hσ (Fintype.card_fin _) hcR
    (pow_pos hp'.pos 21) (fun j => by unfold rawSide; exact pow_pos hp'.pos _)
    (fun j => second_side (rawSide_dvd p j))
    (s.scalar_of_presentation ch hM hT _
      (fun j => Nat.pos_of_mul_pos_right ((hD j).symm ▸ hg)) hD
      (s.of_witt_rows p (fun _ => 1) (fun _ _ _ => le_rfl)
        (fun _ => Nat.one_pos) (fun j => (one_mul (rawSide p j)).symm) hs))

#print axioms box_first_witness
#print axioms box_to_jets
#print axioms box_second_witness
end
end Buchi.S9
