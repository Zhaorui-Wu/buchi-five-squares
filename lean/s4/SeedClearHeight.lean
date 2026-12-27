import FrameRoots

/-! A common rational denominator for the six non-leading coefficients
of the relation of pole weight six. -/
open NumberField Module Buchi.S4.Window MordellPlaneCurves.AbcStatement
namespace Buchi.S4.SeedClear
noncomputable section
variable {E : Type} [Field E] [NumberField E] {U V : ℝ} {x y : E}

structure Entry (x : E) (U : ℝ) : Prop where
  integral : IsIntegral ℤ x
  arch : ∀ ψ : E →+* ℂ, ‖ψ x‖ ≤ Real.exp U

omit [NumberField E] in
theorem Entry.mono (h : Entry x U) (hu : U ≤ V) : Entry x V :=
  ⟨h.integral,fun ψ => (h.arch ψ).trans (Real.exp_le_exp.mpr hu)⟩

omit [NumberField E] in
theorem Entry.mul (hx : Entry x U) (hy : Entry y V) : Entry (x*y) (U+V) := by
  refine ⟨hx.integral.mul hy.integral,fun ψ => ?_⟩
  rw [map_mul,norm_mul,Real.exp_add]
  exact mul_le_mul (hx.arch ψ) (hy.arch ψ) (norm_nonneg _) (Real.exp_pos _).le

theorem Entry.add (hx : Entry x U) (hy : Entry y U) : Entry (x+y) (U+1) := by
  refine ⟨hx.integral.add hy.integral,fun ψ => ?_⟩
  rw [map_add,Real.exp_add]
  apply (norm_add_le _ _).trans
  apply (add_le_add (hx.arch ψ) (hy.arch ψ)).trans
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le

omit [NumberField E] in
theorem Entry.nat (n : ℕ) (hn : (n:ℝ) ≤ Real.exp U) : Entry (n:E) U := by
  refine ⟨isIntegral_natCast n,fun ψ => ?_⟩
  rwa [map_natCast,Complex.norm_natCast]

theorem common (s : Fin 6 → E) (hU : 0 ≤ U) (hs : ∀ i, Height.logHeight₁ (s i) ≤ U) :
    ∃ n : ℕ, n ≠ 0 ∧ Entry (n:E) (7*U) ∧ ∀ i, Entry ((n:E)*s i) (7*U) := by
  choose d hd hd' hi using fun i => NumberField.exists_nat_le_mulHeight₁ (s i)
  let n := ∏ i, d i
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
  have hle : (n:ℝ) ≤ Real.exp (6*U) := by
    have h6 : (6:ℝ) = (Fintype.card (Fin 6):ℝ) := by simp
    rw [h6, Real.exp_nat_mul,← Finset.card_univ,← Finset.prod_const]
    unfold n
    rw [Nat.cast_prod]
    refine Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => (hd' i).trans ?_
    have ht := hs i
    rw [Height.logHeight₁_eq_log_mulHeight₁] at ht
    exact (Real.log_le_iff_le_exp (Height.mulHeight₁_pos _)).mp ht
  have h := Entry.nat (E := E) n hle
  refine ⟨n,hn,h.mono (by linarith),fun i => ⟨?_,?_⟩⟩
  · obtain ⟨k,hk⟩ : d i ∣ n := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rw [hk,Nat.cast_mul,mul_right_comm]
    exact (hi i).mul (isIntegral_natCast k)
  · intro ψ
    rw [map_mul,norm_mul,show 7*U = 6*U+U by ring,Real.exp_add]
    exact mul_le_mul (h.arch ψ) ((Window.NF.archHeight (s i) ψ).trans
      (Real.exp_le_exp.mpr (hs i))) (norm_nonneg _) (Real.exp_pos _).le

theorem square_entries (a b c d e f : E) {l : ℝ} (hl : 1 ≤ l) (hE : finrank ℚ E ≤ B)
    (ha : absoluteLogHeight a ≤ (B:ℝ)^54*l) (hb : absoluteLogHeight b ≤ (B:ℝ)^54*l)
    (hc : absoluteLogHeight c ≤ (B:ℝ)^54*l) (hd : absoluteLogHeight d ≤ (B:ℝ)^54*l)
    (he : absoluteLogHeight e ≤ (B:ℝ)^54*l) (hf : absoluteLogHeight f ≤ (B:ℝ)^54*l) :
    ∃ n : ℕ, n ≠ 0 ∧
      Entry (4*(n:E)*(n*a)) ((B:ℝ)^60*l) ∧
      Entry (4*(n:E)*(n*c)+(n*b)*(n*b)) ((B:ℝ)^60*l) ∧
      Entry (4*(n:E)*(n*e)+2*(n*b)*(n*d)) ((B:ℝ)^60*l) ∧
      Entry (4*(n:E)*(n*f)+(n*d)*(n*d)) ((B:ℝ)^60*l) := by
  let H := (B:ℝ)^55*l
  let U := 7*H
  have hl' := zero_le_one.trans hl
  have hB : (1:ℝ) ≤ B := by exact_mod_cast (by decide : 1 ≤ B)
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hl
  have hu : 7 ≤ U := by unfold U; linarith
  have hh (x : E) (hx : absoluteLogHeight x ≤ (B:ℝ)^54*l) : Height.logHeight₁ x ≤ H := by
    have ht : Height.logHeight₁ x ≤ (B:ℝ)^54*l * (finrank ℚ E:ℝ) :=
      (div_le_iff₀ (Nat.cast_pos.mpr finrank_pos)).mp hx
    exact ht.trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hE)
      (by positivity : 0 ≤ (B:ℝ)^54*l)).trans_eq (by unfold H; ring))
  obtain ⟨n,hn,hn',ht⟩ := common ![a,b,c,d,e,f] (zero_le_one.trans hH) (by
    intro i
    fin_cases i
    · exact hh a ha
    · exact hh b hb
    · exact hh c hc
    · exact hh d hd
    · exact hh e he
    · exact hh f hf)
  have h₂ : Entry (2:E) U := by
    simpa using Entry.nat (E := E) (U := U) 2 (by push_cast; linarith [Real.add_one_le_exp U])
  have h₄ : Entry (4:E) U := by
    simpa using Entry.nat (E := E) (U := U) 4 (by push_cast; linarith [Real.add_one_le_exp U])
  have h₄n := h₄.mul hn'
  have hsum : U+U ≤ U+U+U := by linarith
  have hcost : U+U+U+1 ≤ (B:ℝ)^60*l := by
    calc
      _ ≤ 22*H := by unfold U; linarith only [hH]
      _ ≤ (B:ℝ)^5 * H := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by decide : 22 ≤ B^5)) (zero_le_one.trans hH)
      _ = _ := by unfold H; ring
  refine ⟨n,hn,(h₄n.mul (ht 0)).mono ((le_add_of_nonneg_right zero_le_one).trans hcost),
    ((h₄n.mul (ht 2)).add (((ht 1).mul (ht 1)).mono hsum)).mono hcost,
    ((h₄n.mul (ht 4)).add ((h₂.mul (ht 1)).mul (ht 3))).mono hcost,
    ((h₄n.mul (ht 5)).add (((ht 3).mul (ht 3)).mono hsum)).mono hcost⟩

#print axioms square_entries
end
end Buchi.S4.SeedClear
