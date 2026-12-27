import FlowDerDegree
import JointSlots

open WittVector Polynomial Buchi.S9
namespace Buchi.S7
noncomputable section
variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]
local notation "W" => TruncatedWittVector p 22 R

private theorem flowW_degree {σ : R →+* R[X]} {T S : W}
    (hT : FlowDeg σ 1 T) (hS : FlowDeg σ 85 S) (j : Fin 5) :
    FlowDeg σ 340 (flowW T S j) := by
  have hm (i : Fin 5) : FlowDeg σ 85 (flowMark T S i) := by
    have hc := FlowDeg.nat (p := p) σ i.val
    exact ((hT.mono (by decide : 1 ≤ 85)).add (hc.mul hS)).add
      ((hc.pow_const 2).mono (by decide))
  exact (FlowDeg.prod (Finset.univ.erase j) (flowMark T S) hm).mono
    (by simp [Finset.card_erase_of_mem])

theorem flowUV_degree [CharP R p] (hp : 21 < p) {σ : R →+* R[X]}
    {T S : W} {Y : Fin 5 → W} {η ξ l : W}
    (hT : FlowDeg σ 1 T) (hS : FlowDeg σ 1 S) (hY : ∀ i, FlowDeg σ 1 (Y i))
    (hη : FlowDeg σ 0 η) (hξ : FlowDeg σ 0 ξ) (hl : FlowDeg σ 0 l) :
    FlowDeg σ 340 (flowU T S Y η ξ) ∧ FlowDeg σ 340 (flowV T S Y η ξ l) := by
  have h := flowAt_degree hp hT hS hY hξ (some none)
  have hw := (flowW_degree hT h 1).mul_const hη
  have hv := (flowW_degree hT h 0).mul_const hl
  have ht := hT.mono (by decide : 1 ≤ 340)
  exact ⟨(ht.sub hw).sub ht, (((h.mono (by decide)).add hw).add hv).sub (hS.mono (by decide))⟩

private theorem flowLift_degree (σ : R →+* R[X]) (T : WittVector p R)
    (hT : ∀ j ≤ 21, (σ (T.coeff j)).natDegree ≤ p^j) :
    FlowDeg (slotScale σ (fun _ : Slot => 0)) 1 (flowLift T) := by
  intro j
  rw [flowLift,coeff_truncate,WittVector.map_coeff,slotScale,
    MvPolynomial.eval₂Hom_C,RingHom.comp_apply,coe_mapRingHom,one_mul]
  exact natDegree_map_le.trans (hT j.val (by omega))

theorem flowPhi_degree [CharP R p] (hp : 21 < p)
    (T S : WittVector p R) (Y : Fin 5 → WittVector p R) (σ : R →+* R[X])
    (hT : ∀ j ≤ 21, (σ (T.coeff j)).natDegree ≤ p^j)
    (hS : ∀ j ≤ 21, (σ (S.coeff j)).natDegree ≤ p^j)
    (hY : ∀ i, ∀ j ≤ 21, (σ ((Y i).coeff j)).natDegree ≤ p^j) (i : Slot) (a : Index) :
    (σ ((flowPhi T S Y i).coeff a)).natDegree ≤ 1000 * rawWt p i := by
  let δ := slotScale σ (fun _ : Slot => 0)
  have hη : FlowDeg δ 0 (flowEta p R) := by
    intro j
    simp [δ,flowEta,slotScale]
  have hξ : FlowDeg δ 0 (flowXi p R) := by
    intro j
    by_cases hj : j = 0 <;> simp [δ,flowXi,slotScale,hj]
  have hl : FlowDeg δ 0 (flowLam p R) := by
    intro j
    by_cases hj : j = 0 <;> simp [δ,flowLam,pulse_coeff,slotScale,hj]
  obtain ⟨hu,hv⟩ := flowUV_degree hp (flowLift_degree σ T hT) (flowLift_degree σ S hS)
    (Y := flowLift ∘ Y) (fun j => flowLift_degree σ _ (hY j)) hη hξ hl
  have h : (δ (flowPhi T S Y i)).natDegree ≤ 340 * rawWt p i := by
    unfold flowPhi
    dsimp only
    split
    · exact hv i.2
    · exact hu i.2
  exact (slotScale_coeff_bound σ _ _ a _ h).trans
    ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (by decide : 340 ≤ 1000)))

#print axioms flowUV_degree
#print axioms flowPhi_degree
end
end Buchi.S7
