import SecondConnect

open Polynomial
namespace Buchi.S9
noncomputable section

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [IsAlgClosed k] [CharP k p] [PerfectRing k p]
local notation "P₉" => p ^ 21
local notation "R₉" => BuchiS8.R

/-- The conditional input still required of the homogeneous construction.
    In particular this does not ask for a determinant, no-pole condition,
    witness, unit ideal proof, or a final bounded relation. -/
def SecondReady (c : k[X][X]) : Prop :=
  ∀ (G : (Slots k 21)[X]), (secondScale k p G).natDegree ≤ 5 * R₉ * P₉ →
    ∀ {E : Type} [Field E] [Algebra k E] [CharP E p] (x v : E),
      (∀ f : k[X][X], eval₂RingHom (aeval x).toRingHom v f = 0 ↔ curveStar P₉ c ∣ f) →
      IntermediateField.adjoin (IntermediateField.adjoin k ({x} : Set E)) ({v} : Set E) = ⊤ →
      ∀ {J : Type} [Fintype J] (jets : SecondJetInput p x v G J),
        Nonempty (SecondPresentation p c jets)

private theorem first_to_second_cost {R P : ℕ} (hr : 5 ≤ R) :
    (P-1)*R + 4*R*P ≤ R^23 * P := by
  calc
    _ ≤ P*R + 4*R*P := Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
    _ = 5 * R * P := by ring
    _ ≤ R * R * P := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)
    _ ≤ _ := by
      rw [← sq]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide))

set_option maxHeartbeats 800000 in
theorem two_eliminations {J : Type} (hp : R₉ ^ 22 < p) (z : ℕ)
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
    {ρ : Fin 21 → τ} (hs : s.WittRows p φ M T ρ)
    (ready : SecondReady p (groundPower p 21 F))
    {o : Set (PairSlots k 21)} (B : k[X][X]) (hb : B ≠ 0)
    (db : ∀ i ∈ B.support, (B.coeff i).natDegree + i ≤ R₉)
    (hB : planeLift k p (curveStar P₉ B) ∈ bounded (pairScale k 21 p) o (R₉^24 * P₉)) :
    OrdinaryRelation p (groundPower p 21 F)
      (postFamily p (derived (wittShift (Slots k 21) 21 p)
        (charged p f (z*P₉)) (P₉-1)) o) (R₉^27) := by
  obtain ⟨hprime,G,L,W,_,he,dg,hl',_,hj⟩ :=
    generic_box_to_jets p hp z f F hl hf df hdeg H c U u α hC hc hCF hU hα ht hcR hu
      K s ch hM hT hs
  obtain ⟨E',_,_,_,x,v,hker,hgen,J₂,_,⟨jets⟩⟩ := hj.second_input
  obtain ⟨a⟩ := ready G dg x v hker hgen jets
  obtain ⟨hground,dground⟩ := ground_curve p F hl hf
  have hcost := first_to_second_cost (P := P₉) (show 5 ≤ R₉ by unfold BuchiS8.R; decide +kernel)
  exact a.restore hground dground (prime_without_slots _ hprime)
    ⟨L,bounded_weaken (Set.Subset.refl _) hcost hl',W,sub_eq_iff_eq_add'.mpr he⟩
    B hb db hB

#print axioms two_eliminations
end
end Buchi.S9
