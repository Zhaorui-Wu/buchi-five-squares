import SpecializeHouse
open MordellPlaneCurves.Arithmetic.PlaneModel
open NumberField Module MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers

/-- Only one field of definition is needed, and it may vary with the
coefficient. The bound is on its *normalized* logarithmic height. -/
def Small (z : AA) (N : ℕ) (Y : ℝ) : Prop :=
  ∃ (E : IntermediateField ℚ AA) (_ : NumberField E) (x : E),
    (x:AA) = z ∧ finrank ℚ E ≤ N ∧ absoluteLogHeight x ≤ Y

variable {z : AA} {N : ℕ} {Y W : ℝ}

theorem archHeight {E : Type} [Field E] [NumberField E] (x : E) (σ : E →+* ℂ) :
    ‖σ x‖ ≤ Real.exp (Height.logHeight₁ x) := by
  let v := InfinitePlace.mk σ
  have hp : Real.posLog (v x) ≤ Height.logHeight₁ x := by
    rw [NumberField.logHeight₁_eq]
    apply le_add_of_le_of_nonneg _ (finsum_nonneg fun _ => Real.posLog_nonneg)
    apply (le_mul_of_one_le_left Real.posLog_nonneg
      (Nat.one_le_cast.mpr (show 1 ≤ v.mult from InfinitePlace.mult_pos))).trans
    exact Finset.single_le_sum (f := fun w : InfinitePlace E => (w.mult:ℝ) * Real.posLog (w x))
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ v)
  rw [Real.posLog_eq_log_max_one (apply_nonneg _ _)] at hp
  exact (le_max_right 1 (v x)).trans ((Real.log_le_iff_le_exp
    (zero_lt_one.trans_le (le_max_left _ _))).mp hp)

theorem Small.house (hz : Small z N Y) (hY : 0 ≤ Y) : ∃ d, House z d (N * Y) := by
  obtain ⟨E,inst,x,rfl,hN,hx⟩ := hz
  have h : Height.logHeight₁ x ≤ N * Y := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hY)
    rw [mul_comm]
    exact (div_le_iff₀ (Nat.cast_pos.mpr finrank_pos)).mp hx
  obtain ⟨d,hd,hle,hi⟩ := NumberField.exists_nat_le_mulHeight₁ x
  refine ⟨d,hd.pos,hle.trans ?_,?_,?_⟩
  · rw [Height.logHeight₁_eq_log_mulHeight₁] at h
    exact (Real.log_le_iff_le_exp (Height.mulHeight₁_pos x)).mp h
  · simpa using hi.map (E.val.restrictScalars ℤ)
  · intro σ
    exact (archHeight x (σ.comp E.val.toRingHom)).trans (Real.exp_le_exp.mpr h)

theorem House.mono {d : ℕ} (h : House z d Y) (hW : Y ≤ W) : House z d W :=
  ⟨h.pos,h.den.trans (Real.exp_le_exp.mpr hW),h.integral,
    fun σ => (h.arch σ).trans (Real.exp_le_exp.mpr hW)⟩

/-- Multiply the individual positive denominators. No term proportional to
the degree of their compositum enters. -/
theorem commonDenominator {I : Type} [Fintype I] (z : I → AA)
    (hz : ∀ i, Small (z i) N Y) (hY : 0 ≤ Y) (hW : Fintype.card I * (N * Y) ≤ W) :
    ∃ d, ∀ i, House (z i) d W := by
  classical
  choose d hd using fun i => (hz i).house hY
  let D := ∏ i, d i
  have hD : 0 < D := Finset.prod_pos fun i _ => (hd i).pos
  have hle : (D:ℝ) ≤ Real.exp W := by
    apply le_trans _ (Real.exp_le_exp.mpr hW)
    rw [Real.exp_nat_mul,← Finset.card_univ,← Finset.prod_const]
    unfold D
    rw [Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => (hd i).den)
  refine ⟨D,fun i => ⟨hD,hle,?_,?_⟩⟩
  · obtain ⟨m,hm⟩ : d i ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rw [hm,Nat.cast_mul,mul_right_comm]
    exact (hd i).integral.mul (isIntegral_natCast m)
  · intro σ
    have : Nonempty I := ⟨i⟩
    have hc : (1:ℝ) ≤ Fintype.card I := Nat.one_le_cast.mpr Fintype.card_pos
    exact ((hd i).mono ((le_mul_of_one_le_left (by positivity) hc).trans hW)).arch σ

#print axioms commonDenominator
end Buchi.S4.Window.NF
