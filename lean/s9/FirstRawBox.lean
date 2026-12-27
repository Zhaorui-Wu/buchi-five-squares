import GenericToJets

open Polynomial
namespace Buchi.S9

def firstRawLength (p : ℕ) (i : Fin 21) := firstG * p^21 / rawSide p i

theorem firstRaw_side (p : ℕ) (i : Fin 21) :
    rawSide p i * firstRawLength p i = firstG * p^21 :=
  Nat.mul_div_cancel' (Nat.dvd_mul_left_of_dvd (rawSide_dvd p i) _)

variable {k J : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
local notation "P₉" => p ^ 21
local notation "R₉" => BuchiS8.R

/-- The first box with raw weights for both division and the low-row
    cutoff. Its common side weight is still firstG * P. -/
theorem raw_first_witness [Infinite k] {σ : Type} [Fintype σ] (hσ : Fintype.card σ = 45)
    {H : MvPolynomial σ k} {w : σ → ℕ} {c : ℕ} {S : Set σ}
    {U : J → MvPolynomial σ k} {u : J → ℕ}
    (hC : Prime H) (hc : MvPolynomial.IsWeightedHomogeneous w H c)
    (ht : H ∈ MvPolynomial.supported k S) (hcR : c < R₉)
    (hu : ∀ j, MvPolynomial.IsWeightedHomogeneous w (U j) (u j))
    (s : Reduction.System (firstRawLength p) (rawSide p) (rawSide p)
      w (reserve9*P₉) (44*BuchiS8.A*P₉) (Ideal.span (Set.range U)))
    {τ L E J' : Type} [Field L] [Infinite L] [Field E] [Algebra E L] [Fintype J']
    {φ : MvPolynomial σ k →+* MvPolynomial τ L}
    (ch : Reduction.System.Chart H S φ)
    {M : Option (Fin 21) × J' → L} {T : J' → MvPolynomial (Fin 21) E}
    (hM : AlgebraicIndependent E M) (hT : Ideal.span (Set.range T) = ⊤)
    {ρ : Fin 21 → τ} (hs : s.WittRows p φ M T ρ) :
    ∃ n, Witness w S H c U u n ∧ n ≤ 2*R₉*P₉ := by
  have hp := (Fact.out : p.Prime).pos
  have hD (j : Fin 21) : firstRawLength p j * rawSide p j = firstG * P₉ :=
    (Nat.mul_comm ..).trans (firstRaw_side p j)
  have hg := Nat.mul_pos (Nat.zero_lt_of_lt firstG_spec.1) (pow_pos hp 21)
  have hfirst := Reduction.first p (a := firstRawLength p) (r := rawSide p)
    (f := fun _ => 1) (P := P₉) (H := H) (S := S) (w := w) (c := c) (U := U) (u := u)
  rw [show (fun i => 1 * rawSide p i) = rawSide p by funext i; exact one_mul _] at hfirst
  exact hfirst s hC hc ht hu hσ (Fintype.card_fin _) hcR
    (pow_pos hp 21) (fun j => pow_pos hp _) (fun _ => by decide)
    (fun j => by rw [one_mul]; exact firstRaw_side p j)
    (s.scalar_of_presentation ch hM hT _
      (fun j => Nat.pos_of_mul_pos_right ((hD j).symm ▸ hg)) hD
      (s.of_witt_rows p (fun _ => 1) (fun _ _ _ => le_rfl)
        (fun _ => Nat.one_pos) (fun j => (one_mul (rawSide p j)).symm) hs))

#print axioms raw_first_witness

/-- All of (9.2), (9.3) and the vertical jets are over the original k. -/
theorem raw_box_to_jets [IsAlgClosed k] (hp : R₉ ^ 22 < p) (z : ℕ)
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
    (fun hd hsupp hv => raw_first_witness p (by simp [Increments, Idx])
      (prime_extension K hC) hd hsupp hcR hv s ch hM hT hs)
  exact witness_finite p hp z f F hl hf df hdeg H c U u α n hC hc hCF hU hα hw hn

#print axioms raw_box_to_jets
end Buchi.S9
