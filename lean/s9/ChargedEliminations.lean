import FinalCharge
import TwoEliminations

open Polynomial
namespace Buchi.S9
noncomputable section

local notation "R₉" => BuchiS8.R

section
variable {k E J : Type} [Field k] [Field E] [Algebra k E] {p : ℕ} [Fact p.Prime]
    [IsAlgClosed k] [CharP k p] [PerfectRing k p] [CharP E p]
    {x v : E} {G : (Slots k 21)[X]} {jets : SecondJetInput p x v G J}
    {c : k[X][X]} {s o : Set (PairSlots k 21)}
local notation "P₉" => p ^ 21

private theorem SecondPresentation.restore_slack [Fintype J] (a : SecondPresentation p c jets)
    (hc : Prime c) (dc : 0 < c.natDegree) (hF : Prime (curveStar P₉ c))
    (hG : RowMod (pairScale k 21 p) s (R₉^23 * P₉)
      (planeLift k p (curveStar P₉ c)) (slotLift k p G))
    (B : k[X][X]) (hb : B ≠ 0) (db : ∀ i ∈ B.support, (B.coeff i).natDegree + i ≤ R₉)
    (hB : planeLift k p (curveStar P₉ B) ∈ bounded (pairScale k 21 p) o (R₉^24 * P₉)) :
    OrdinaryRelation p c (postFamily p s o) (R₉^26 + 1) := by
  have hr : 2 ≤ R₉ := by unfold BuchiS8.R; decide +kernel
  obtain ⟨n,hw,hn⟩ := a.contract
  obtain ⟨Q,L,W,hq,he,hl,dq,dw⟩ := second_relation hr (Fact.out : p.Prime).pos
    _ hF a.H a.d a.U a.u a.hH a.hd a.hF (a.low_rows hG) hw hn
  exact restore_final_slack p hr c B hc dc hF hb db
    (bounded_weaken (Set.subset_union_right (s := secondFamily p s)) le_rfl hB)
    Q L W hq he (bounded_weaken Set.subset_union_left le_rfl hl) dq dw

end

private theorem charge_budgets {R P : ℕ} (hr : 5 ≤ R) :
    (P-1)*R + 4*R*P ≤ R^23 * P ∧ R^26 + 1 + 2*R ≤ R^27 := by
  constructor
  · calc
      _ ≤ P*R + 4*R*P := Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
      _ = 5 * R * P := by ring
      _ ≤ R * R * P := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)
      _ ≤ _ := by
        rw [← sq]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide))
  · have h : R ≤ R^26 := Nat.le_self_pow (by decide) _
    calc
      _ ≤ 5 * R^26 := by omega
      _ ≤ R * R^26 := Nat.mul_le_mul_right _ hr
      _ = _ := by rw [← pow_succ']

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [IsAlgClosed k] [CharP k p] [PerfectRing k p]
local notation "P₉" => p ^ 21

/- After the first jet extraction, all charge estimates are independent
    of the auxiliary weights used for the first reduction box. -/
set_option maxHeartbeats 800000 in
theorem charged_of_jets (z : ℕ) (f : MvPolynomial (Increments 21) k)
    (F : k[X][X]) (hl : 0 < F.natDegree) (hf : Prime F)
    (hdeg : ∀ β ∈ f.support, Finsupp.weight (rawWt p) β ≤ 2 * R₉ * P₉)
    (jets₁ :
      let C₀ := groundPower p 21 F
      let Cstar : (Slots k 21)[X] := (curveStar P₉ C₀).map MvPolynomial.C
      Prime Cstar ∧ ∃ (G : (Slots k 21)[X]) (B W : PairSlots k 21), ¬ Cstar ∣ G ∧
        MvPolynomial.C (expand _ P₉ G) = B + MvPolynomial.C (expand _ P₉ Cstar) * W ∧
        (pairScale k 21 p (MvPolynomial.C (expand _ P₉ G))).natDegree ≤ 5 * R₉ * P₉ ∧
        B ∈ bounded (pairScale k 21 p)
          (derived (wittShift (Slots k 21) 21 p) (charged p f (z*P₉)) (P₉-1))
          ((P₉-1)*R₉ + 4 * R₉ * P₉) ∧
        (pairScale k 21 p W).natDegree ≤ 4 * R₉ * P₉ - (P₉-1) ∧
        CurveJets p C₀ G)
    (ready : SecondReady p (groundPower p 21 F))
    {o : Set (PairSlots k 21)} (B : k[X][X]) (hb : B ≠ 0)
    (db : ∀ i ∈ B.support, (B.coeff i).natDegree + i ≤ R₉)
    (hB : planeLift k p (curveStar P₉ B) ∈ bounded (pairScale k 21 p) o (R₉^24 * P₉))
    (lam : ℕ) (ho : ∀ g ∈ o, g ∈ paid p f (lam*P₉)) :
    OrdinaryRelation p (groundPower p 21 F)
      (charged p f (max (z+135) (lam+3)*P₉)) (R₉^27) := by
  obtain ⟨hprime,G,L,W,_,he,dg,hl',_,hj⟩ := jets₁
  obtain ⟨E',_,_,_,x,v,hker,hgen,J₂,_,⟨jets⟩⟩ := hj.second_input
  obtain ⟨a⟩ := ready G dg x v hker hgen jets
  obtain ⟨hground,dground⟩ := ground_curve p F hl hf
  obtain ⟨hcost,hend⟩ := charge_budgets (P := P₉)
    (show 5 ≤ R₉ by unfold BuchiS8.R; decide +kernel)
  obtain ⟨A,hA,da,ha⟩ := a.restore_slack hground dground (prime_without_slots _ hprime)
    ⟨L,bounded_weaken (Set.Subset.refl _) hcost hl',W,sub_eq_iff_eq_add'.mpr he⟩
    B hb db hB
  have hpaid := post_bounded p f z lam ho hdeg ha
  refine ⟨A,hA,fun i hi => (da i hi).trans ((Nat.le_add_right _ _).trans hend),?_⟩
  exact bounded_weaken (Set.Subset.refl _) (by rw [← add_mul]; exact Nat.mul_le_mul_right _ hend)
    hpaid

set_option maxHeartbeats 800000 in
theorem charged_eliminations {J : Type} (hp : R₉ ^ 22 < p) (z : ℕ)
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
    (hB : planeLift k p (curveStar P₉ B) ∈ bounded (pairScale k 21 p) o (R₉^24 * P₉))
    (lam : ℕ) (ho : ∀ g ∈ o, g ∈ paid p f (lam*P₉)) :
    OrdinaryRelation p (groundPower p 21 F)
      (charged p f (max (z+135) (lam+3)*P₉)) (R₉^27) := by
  exact charged_of_jets p z f F hl hf hdeg
    (generic_box_to_jets p hp z f F hl hf df hdeg H c U u α hC hc hCF hU hα ht hcR hu
      K s ch hM hT hs) ready B hb db hB lam ho

#print axioms charged_eliminations
end
end Buchi.S9
