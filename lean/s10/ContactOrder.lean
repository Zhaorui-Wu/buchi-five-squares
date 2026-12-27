import Constants
import ContactNumbers
import SurvivalBudget
import LocalJets

/-! §10.2. Vanishing of the lifted charged derivatives gives the local
weighted jet bound in all twenty-two second-vector coordinates. -/
open Buchi.S9
namespace Buchi.S10

theorem contact_weight (p : ℕ) (b : Fin 22 →₀ ℕ) :
    wt p (b.mapDomain (fun i : Fin 22 => (true,i))) = Finsupp.weight (cWt p) b := by
  have hw (i : Fin 22) : cost p true i.val = cWt p i := by
    by_cases h : i.val = 0 <;> simp [cost, cWt, h]
  have hinj : Function.Injective (fun i : Fin 22 => (true,i)) :=
    fun _ _ h => congrArg Prod.snd h
  have ht (a : Increments 21 →₀ ℕ) :
      wt p a = Finsupp.weight (fun i : Increments 21 => cost p i.1 i.2.val) a := by
    simp [Finsupp.weight_eq_sum, wt, mul_comm]
  rw [ht, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj hinj, Finsupp.weight_apply]
  simp only [hw]

private theorem contact_budget (p : ℕ) :
    3*(42*BuchiS8.delta₀)*p^21 + s*p^21 = 3*(a-reserve9-100)*p^21 := by
  rw [← add_mul, show 3*(42*BuchiS8.delta₀) + s = 3*(a-reserve9-100) by decide +kernel]

variable {k L : Type} [Field k] [Field L] (p : ℕ) [Fact p.Prime]

theorem contact_order (f : MvPolynomial (Increments 21) k)
    (u : PairSlots k 21 →+* L) (π : PairSlots k 21 →+* MvPolynomial (Fin 22) L)
    (e : MvPolynomial (Fin 22) L ≃ₐ[L] MvPolynomial (Fin 22) L)
    (hshift : ∀ g b, (e (π g)).coeff b =
      u ((fullShift k p g).coeff (b.mapDomain (fun i : Fin 22 => (true,i)))))
    (hlift : ∀ i : Increments 21 →₀ ℕ, wt p i ≤ 3*(a-reserve9-100)*p^21 →
      u ((pairShift k 21 p f).coeff i) = 0) :
    ∀ g ∈ rawFamily p f (42*BuchiS8.delta₀*p^21), π g ∈ jetIdeal (cWt p) e (s*p^21) := by
  have hz (y : PairSlots k 21) (hy : y ∈ paid p f (3*(a-reserve9-100)*p^21)) : u y = 0 := by
    unfold paid at hy
    induction hy using AddSubgroup.closure_induction with
    | mem t ht =>
      obtain ⟨i,hi,rfl⟩ := ht
      exact hlift i hi
    | zero => exact map_zero _
    | add y z _ _ hy hz => rw [map_add, hy, hz, zero_add]
    | neg y _ hy => rw [map_neg, hy, neg_zero]
  intro g hg
  have hp : g ∈ paid p f (3*(42*BuchiS8.delta₀)*p^21) := by
    obtain ⟨i,hi,rfl⟩ := hg
    apply AddSubgroup.subset_closure
    refine ⟨i, ?_, rfl⟩
    rw [mul_assoc]
    exact (wt_le_three_raw p i).trans (Nat.mul_le_mul_left _ hi)
  apply jet_mem_iff.mpr
  intro b hb
  by_contra! h
  apply MvPolynomial.mem_support_iff.mp hb
  rw [hshift]
  apply hz
  rw [← contact_budget]
  exact paid_shift p f hp _ ((contact_weight p b).trans_le h.le)

#print axioms contact_order
end Buchi.S10
