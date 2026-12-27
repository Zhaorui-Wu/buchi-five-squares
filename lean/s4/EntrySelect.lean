import EntryRows
import PoleShift

open Module MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR.EntryRows
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} [NumberField E]
  {K I : Type} [Field K] [NumberField K] [Algebra E K] [IsGalois E K] [Fintype I]
  {m n : ℕ} {l : ℝ}

theorem Bounded.relax {b : Row K} (h : Bounded b l) (d t : ℕ) :
    Bounded (b.relax d t) l := by
  obtain ⟨he,hk,hα,hy⟩ := h
  exact ⟨he,(b.relax_order d t).trans hk,hα,fun i hi => hy i (hi.trans (b.relax_order d t))⟩

/-- The extra factor from summing the scalar estimates fits inside the
original height budget without increasing the final bound. -/
theorem cost (hn : n ≤ B) (hl : 1 ≤ l) :
    2 * ((Fintype.card (Col n) : ℝ)^2 * (1 + 10*(B:ℝ)^18 * l)) ≤ (B:ℝ)^25*l := by
  let m := Fintype.card (Col n)
  have hm : m ≤ 6*B^3 := by
    rw [show m = n*(4*B^2+8+1) by simp only [m,Fintype.card_prod,Fintype.card_fin]]
    exact (Nat.mul_le_mul_right _ hn).trans (by decide +kernel)
  have hh : 2 * ((m:ℝ)^2 * (1 + 10*(B:ℝ)^18)) ≤ (B:ℝ)^25 := by
    exact_mod_cast (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (1+10*B^18)
      (Nat.pow_le_pow_left hm 2))).trans (by decide +kernel : 2*((6*B^3)^2*(1+10*B^18)) ≤ B^25)
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (zero_le_one.trans hl))
  rw [mul_assoc 2,mul_assoc ((m:ℝ)^2),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add hl le_rfl) (sq_nonneg _)) (by norm_num)

/-- Select an E-rational numerator with all specified branch vanishing
orders, outside a lower-dimensional space W. -/
theorem chooseOnBranches (r : I → Row K) (hm : m = 4*B^2+8) (hn : n ≤ B) (hl : 1 ≤ l)
    (hr : ∀ i, Bounded (r i) l) (hs : Closed E r)
    (W : Submodule K (Fin n × Fin (m+1) → K))
    (hd : finrank K W < finrank K (solutions (system n m (below r)))) :
    ∃ N : Fin n → Polynomial E, NumeratorData N l ∧
      (∀ i, PowerSeries.X ^ (r i).order ∣ (r i).expand m N) ∧ coeffVector K m N ∉ W := by
  let A := system n m (below r)
  have hh := EntryRows.system_height _ hn hm hl (EntryRows.below_bounded hr)
  obtain ⟨b,u,hu,hb⟩ := descendBasis A (by positivity) hh (system_stable (below_closed hs))
  have he : ∃ t, (b t).val ∉ W := by
    by_contra! h
    have hw : W.comap (solutions A).subtype = ⊤ :=
      (Submodule.eq_top_iff_forall_basis_mem b).mpr h
    apply hd.not_ge
    apply Submodule.finrank_mono
    intro x hx
    change (⟨x,hx⟩ : solutions A) ∈ W.comap (solutions A).subtype
    rw [hw]
    exact Submodule.mem_top
  obtain ⟨t,ht⟩ := he
  have hx : coeffVector K m (pack (u t)) = (b t).val := by
    funext j
    exact (congrArg (algebraMap E K) (pack_coeff (u t) j.1 j.2)).trans (hu t j)
  have hc : 2 * ((Fintype.card (Fin n × Fin (m+1)) : ℝ)^2 * (1 + 10*(B:ℝ)^18 * l)) ≤
      (B:ℝ)^25*l := by rw [hm]; exact EntryRows.cost hn hl
  refine ⟨pack (u t), packData _ hm (fun j => (hb t j).trans hc),
    (below_kernel _ _).mp ?_,by rwa [hx]⟩
  rw [hx]
  exact (b t).property

#print axioms cost
#print axioms chooseOnBranches
end Buchi.S4.Window.NF.RR.EntryRows
