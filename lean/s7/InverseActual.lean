import FlowDegree
import InverseRaw
import InverseDilation

open Polynomial Buchi.S9
namespace Buchi.S7
noncomputable section

variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]
variable (T S : WittVector p R) (Y : Fin 5 → WittVector p R)

/-- Raw support of the actual 22-slot map. A term involving a current
slot can only come from the linear or at least quadratic parts: the
additive carry is supported on strictly lower slots. -/
theorem flowPhi_raw (i : Slot) (a : Index) (ha : a ∈ (flowPhi T S Y i).support)
    (he : a ≠ unitSlot i) : RawSlot p i a := by
  refine ⟨flow_order T S Y i ha,flow_first_order T S Y i ha,flow_level T S Y i ha,?_⟩
  by_cases hl : ∀ j ∈ a.support, j.2.val < i.2.val
  · exact Or.inl hl
  right
  by_cases hw : 2 * rawWt p i ≤ raw p a
  · exact Or.inl hw
  right
  let U := incFull T S Y i.1
  let L := incLin T S Y i.1
  have hc : a ∉ (U.coeff i.2 - L.coeff i.2 - (U-L).coeff i.2).support :=
    fun h => hl (mask_support (flow_carry T S Y i) h)
  have hr : a ∉ ((U-L).coeff i.2).support :=
    fun h => hw (flow_remainder_order T S Y i h)
  have hh : a ∈ (L.coeff i.2).support := by
    by_contra hn
    have h := MvPolynomial.notMem_support_iff.mp hc
    simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
      MvPolynomial.notMem_support_iff.mp hn, MvPolynomial.notMem_support_iff.mp hr,
      sub_zero] at h
    rw [flowPhi_eq] at ha
    exact MvPolynomial.mem_support_iff.mp ha h
  push Not at hl
  obtain ⟨b,hb⟩ := low_unit (flow_lin_order T S Y i hh) hl
  have hb' : i.1 ≠ b := by
    intro h
    apply he
    rw [hb,← h]
  have ht : i.1 = true := by
    by_contra hn
    have hi := Bool.eq_false_iff.mpr hn
    have hk := flow_first_order T S Y i ha hi
    have hb'' : b = true := by
      cases b
      · exact (hb' hi).elim
      · rfl
    rw [hb,hb''] at hk
    have hz : 0 < rawWt p i := pow_pos (Fact.out : p.Prime).pos _
    simp [etaRaw,etaWt,unitSlot,Finsupp.weight_single] at hk
    omega
  have hf : b = false := by
    cases b
    · rfl
    · exact (hb' ht).elim
  exact ⟨ht,by rw [hb,hf]⟩

/-- The actual finite Witt increment map satisfies all the hypotheses
for denominator-free triangular inversion. The input only imposes the
raw degree bound on the original base and root slots. -/
theorem flowPhi_forward [CharP R p] (hp : 21 < p) (σ : R →+* R[X])
    (hT : ∀ j ≤ 21, (σ (T.coeff j)).natDegree ≤ p^j)
    (hS : ∀ j ≤ 21, (σ (S.coeff j)).natDegree ≤ p^j)
    (hY : ∀ i, ∀ j ≤ 21, (σ ((Y i).coeff j)).natDegree ≤ p^j) :
    Forward p σ (markProd (T.coeff 0) (S.coeff 0) * ∏ i, (Y i).coeff 0) (flowPhi T S Y) := by
  refine forward_of_raw (Y := fun i => (Y i).coeff 0)
    (by simpa using hT 0 (by decide)) (by simpa using hS 0 (by decide))
    (fun i => by simpa using hY i 0 (by decide))
    (flowPhi_diag T S Y) (flowPhi_raw T S Y) ?_
  exact fun i a _ _ => flowPhi_degree hp T S Y σ hT hS hY i a

#print axioms flowPhi_raw
#print axioms flowPhi_forward
end
end Buchi.S7
