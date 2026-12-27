import Mathlib

/-! Lift surjectivity on residue jets to finite branch jets.  Each correction
is multiplied by the local parameter, increasing the precision by at least
one simultaneously on all branches; no assumption on the leading terms
of the entries of the matrix is needed. -/

open PowerSeries
namespace Buchi.S2
noncomputable section
variable {k : Type} [Field k] {I : Type} {d : ℕ}

private theorem tail_mod_param (e : ℕ) (ψ a : k⟦X⟧)
    (h : min (e : ℕ∞) ψ.order ≤ a.order) :
    ∃ b : k⟦X⟧, (e : ℕ∞) ≤ (a - ψ * b).order := by
  by_cases he : (e : ℕ∞) ≤ a.order
  · exact ⟨0,by simpa⟩
  have hp : ψ.order ≤ a.order := (min_le_iff.mp h).resolve_left he
  have hn : ψ ≠ 0 := by
    intro hz
    rw [hz,order_zero] at hp
    exact he (le_top.trans hp)
  have hx : X ^ ψ.order.toNat ∣ a :=
    X_pow_dvd_iff.mpr (nat_le_order_iff.mp (by rwa [coe_toNat_order hn]))
  obtain ⟨p,he⟩ := hx
  obtain ⟨q,hq⟩ := (show ψ.divXPowOrder ∣ p from (isUnit_divided_by_X_pow_order hn).dvd)
  refine ⟨q,?_⟩
  rw [he,hq,← mul_assoc,X_pow_order_mul_divXPowOrder,sub_self,order_zero]
  exact le_top

private theorem branch_lift (e n : I → ℕ) (ψ : I → k⟦X⟧) (r : I → Fin d → k⟦X⟧)
    (hzero : ∀ i, (ψ i).constantCoeff = 0)
    (hψ : ∀ i, (n i : ℕ∞) = min (e i : ℕ∞) (ψ i).order)
    (hjet : ∀ a : ∀ i, Fin (n i) → k, ∃ v : Fin d → k,
      ∀ i (j : Fin (n i)), coeff j.val (∑ l, C (v l) * r i l) = a i j)
    (m : ℕ) (a : I → k⟦X⟧) :
    ∃ v : Fin d → k⟦X⟧, ∀ i, min (e i : ℕ∞) (m : ℕ∞) ≤
      (a i - ∑ l, subst (ψ i) (v l) * r i l).order := by
  induction m generalizing a with
  | zero => exact ⟨0, fun i => by simp⟩
  | succ m ih =>
    obtain ⟨c,hc⟩ := hjet (fun i j => coeff j.val (a i))
    let s (i : I) := ∑ l, C (c l) * r i l
    have h (i : I) : min (e i : ℕ∞) (ψ i).order ≤ (a i - s i).order := by
      rw [← hψ,nat_le_order_iff]
      intro j hj
      rw [map_sub,sub_eq_zero]
      exact (hc i ⟨j,hj⟩).symm
    choose b hb using fun i => tail_mod_param (e i) (ψ i) _ (h i)
    obtain ⟨v,hv⟩ := ih b
    refine ⟨fun l => C (c l) + X * v l, fun i => ?_⟩
    have hs := HasSubst.of_constantCoeff_zero' (hzero i)
    let t := ∑ l, subst (ψ i) (v l) * r i l
    have he : (∑ l, subst (ψ i) (C (c l) + X * v l) * r i l) = s i + ψ i * t := by
      unfold s t
      simp only [subst_add hs,subst_mul hs,subst_C,subst_X hs,add_mul,Finset.sum_add_distrib,
        mul_assoc,Finset.mul_sum]
      rfl
    rw [he,show a i - (s i + ψ i * t) =
        (a i - s i - ψ i * b i) + ψ i * (b i - t) by ring]
    refine le_trans (le_min ((min_le_left _ _).trans (hb i)) ?_) (min_order_le_order_add _ _)
    rw [order_mul, Nat.cast_succ]
    refine le_trans ?_ (add_le_add (one_le_order_iff_constCoeff_eq_zero.mpr (hzero i)) (hv i))
    rw [add_comm (1:ℕ∞)]
    rcases le_total (e i : ℕ∞) m with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans le_self_add
    · rw [min_eq_right h]
      exact min_le_right _ _

theorem branch_nakayama [Fintype I] (e n : I → ℕ) (ψ : I → k⟦X⟧)
    (r : I → Fin d → k⟦X⟧) (hzero : ∀ i, (ψ i).constantCoeff = 0)
    (hψ : ∀ i, (n i : ℕ∞) = min (e i : ℕ∞) (ψ i).order)
    (hjet : ∀ a : ∀ i, Fin (n i) → k, ∃ v : Fin d → k,
      ∀ i (j : Fin (n i)), coeff j.val (∑ l, C (v l) * r i l) = a i j) :
    ∀ a : ∀ i, Fin (e i) → k, ∃ v : Fin d → k⟦X⟧,
      ∀ i (j : Fin (e i)), coeff j.val (∑ l, subst (ψ i) (v l) * r i l) = a i j := by
  intro a
  let A (i : I) := PowerSeries.mk fun j => if h : j < e i then a i ⟨j,h⟩ else 0
  obtain ⟨v,hv⟩ := branch_lift e n ψ r hzero hψ hjet (Finset.univ.sup e) A
  refine ⟨v,fun i j => ?_⟩
  have h := hv i
  have hi : e i ≤ Finset.univ.sup e := Finset.le_sup (Finset.mem_univ i)
  rw [min_eq_left (Nat.cast_le.mpr hi),nat_le_order_iff] at h
  have hz := h j.val j.isLt
  rw [map_sub,sub_eq_zero] at hz
  simpa [A,j.isLt] using hz.symm

#print axioms branch_nakayama
end
end Buchi.S2
