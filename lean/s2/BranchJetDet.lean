import Mathlib
import BranchNakayama
import LocalDet

/-! A local intersection-length criterion. Independent initial jets
lift to a quotient of the cokernel of the power series matrix. -/
open Module PowerSeries
namespace Buchi.S2
noncomputable section
variable {k I : Type} [Field k] [Fintype I] {d : ℕ}

theorem jet_det (M : Matrix (Fin d) (Fin d) (PowerSeries k))
    (e n : I → ℕ) (ψ : I → k⟦X⟧) (r : I → Fin d → k⟦X⟧)
    (hzero : ∀ i, (ψ i).constantCoeff = 0)
    (hψ : ∀ i, (n i : ℕ∞) = min (e i : ℕ∞) (ψ i).order)
    (hjet : ∀ a : ∀ i, Fin (n i) → k, ∃ v : Fin d → k,
      ∀ i (j : Fin (n i)), coeff j.val (∑ l, C (v l) * r i l) = a i j)
    (he : ∀ i j, (e i : ℕ∞) ≤ PowerSeries.order
      (∑ l, (subst (ψ i) (M l j) : k⟦X⟧) * r i l)) :
    ((∑ i, e i : ℕ) : ℕ∞) ≤ M.det.order := by
  let ρ (i : I) : k⟦X⟧ →ₐ[k] k⟦X⟧ :=
    substAlgHom (HasSubst.of_constantCoeff_zero' (hzero i))
  have hρ (i : I) (v : k⟦X⟧) : ρ i v = (subst (ψ i) v : k⟦X⟧) := by
    unfold ρ
    rw [coe_substAlgHom]
  let L : (Fin d → k⟦X⟧) →ₗ[k] (∀ i, Fin (e i) → k) :=
    { toFun := fun v i j => coeff j.val (∑ l, ρ i (v l) * r i l)
      map_add' := by
        intro v w
        funext i j
        simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro a v
        funext i j
        simp only [Pi.smul_apply,map_smul,smul_mul_assoc,← Finset.smul_sum,RingHom.id_apply] }
  have hs : Function.Surjective L := by
    intro a
    obtain ⟨v,hv⟩ := branch_nakayama e n ψ r hzero hψ hjet a
    refine ⟨v,funext fun i => funext fun j => ?_⟩
    change coeff j.val (∑ l, ρ i (v l) * r i l) = a i j
    simp only [hρ]
    exact hv i j
  have hL (v : Fin d → k⟦X⟧) : L (M.mulVec v) = 0 := by
    funext i j
    change coeff j.val (∑ l, ρ i (M.mulVec v l) * r i l) = 0
    have hh : (∑ l, ρ i (M.mulVec v l) * r i l) =
        ∑ t, ρ i (v t) * (∑ l, ρ i (M l t) * r i l) := by
      simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hh,map_sum]
    apply Finset.sum_eq_zero
    intro t _
    apply coeff_of_lt_order
    refine lt_of_lt_of_le (Nat.cast_lt.mpr j.isLt) ?_
    rw [order_mul]
    have hb : (e i : ℕ∞) ≤ (∑ l, ρ i (M l t) * r i l).order := by
      simp only [hρ]
      exact he i t
    apply le_trans hb
    exact le_add_self
  have h := local_det M L hs hL
  rw [finrank_pi_fintype] at h
  simpa only [finrank_pi,Fintype.card_fin] using h

#print axioms jet_det
end
end Buchi.S2
