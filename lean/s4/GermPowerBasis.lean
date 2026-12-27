import GermNormalBasis
import RadicalJets

/-! TwoRadicals §4: a spanning family of integral monomials of length
at most d-1 in an arbitrary collection of small generators. The length
is independent of the number of generators. -/

open Module IntermediateField Buchi.S4.Window
open scoped Pointwise
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4
noncomputable section
variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] {S : Set K}

private theorem stable_full (hs : IntermediateField.adjoin ℚ S = ⊤)
    (V : Submodule ℚ K) (h₁ : (1:K) ∈ V)
    (hm : ∀ x ∈ S, ∀ y ∈ V, x*y ∈ V) : V = ⊤ := by
  have ha : Algebra.adjoin ℚ S = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun _ _ => Algebra.IsAlgebraic.isAlgebraic _)).mp hs
  apply top_unique
  intro x _
  have h : ∀ y ∈ V, x*y ∈ V := by
    refine Algebra.adjoin_induction (p := fun z _ => ∀ y ∈ V, z*y ∈ V)
      hm ?_ ?_ ?_ (show x ∈ Algebra.adjoin ℚ S by rw [ha]; trivial)
    · intro a y hy
      rw [← Algebra.smul_def]
      exact V.smul_mem _ hy
    · intro a b _ _ h₁ h₂ y hy
      rw [add_mul]
      exact V.add_mem (h₁ y hy) (h₂ y hy)
    · intro a b _ _ h₁ h₂ y hy
      rw [mul_assoc]
      exact h₁ _ (h₂ _ hy)
  simpa only [mul_one] using h 1 h₁

theorem span_short_products (hs : IntermediateField.adjoin ℚ S = ⊤) :
    Submodule.span ℚ ((insert (1:K) S)^(finrank ℚ K - 1)) = ⊤ := by
  let V := Submodule.span ℚ (insert (1:K) S)
  have hv : (1:K) ∈ V := Submodule.subset_span (Set.mem_insert _ _)
  have step (n : ℕ) : V^n ≤ V^(n+1) := by
    intro y hy
    rw [pow_succ']
    simpa using Submodule.mul_mem_mul hv hy
  have one (n : ℕ) : (1:K) ∈ V^n := by
    induction n with
    | zero => rw [pow_zero]; exact Submodule.one_le.mp le_rfl
    | succ n ih => exact step n ih
  have dim (n : ℕ) : V^n ≠ ⊤ → n+1 ≤ finrank ℚ ↥(V^n) := by
    induction n with
    | zero =>
      intro _
      apply finrank_pos_iff.mpr
      exact ⟨⟨⟨1,one 0⟩,0,fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
    | succ n ih =>
      intro h
      have hn : V^n ≠ ⊤ := fun he => h (top_unique (he ▸ step n))
      have lt : V^n < V^(n+1) := by
        refine lt_of_le_of_ne (step n) fun he => hn (stable_full hs _ (one n) ?_)
        intro x hx y hy
        rw [he, pow_succ']
        exact Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_insert_of_mem _ hx)) hy
      exact Nat.succ_le_of_lt ((ih hn).trans_lt (Submodule.finrank_lt_finrank_of_lt lt))
  rw [← Submodule.span_pow]
  change V^(finrank ℚ K-1) = ⊤
  by_contra h
  apply h
  apply Submodule.eq_top_of_finrank_eq
  have hp : 0 < finrank ℚ K := finrank_pos
  exact le_antisymm (Submodule.finrank_le _) ((Nat.sub_add_cancel hp).symm.le.trans (dim _ h))

theorem small_basis_of_generators (hs : IntermediateField.adjoin ℚ S = ⊤) {U : ℝ}
    (hu : 0 ≤ U) (hb : ∀ ψ : K →+* ℂ, ∀ x ∈ S, ‖ψ x‖ ≤ Real.exp U)
    (hi : ∀ x ∈ S, IsIntegral ℤ x) :
    ∃ (I : Type) (_ : Fintype I) (b : Basis I ℚ K),
      (∀ ψ : K →+* ℂ, ∀ i, ‖ψ (b i)‖ ≤ Real.exp (((finrank ℚ K - 1 : ℕ):ℝ)*U)) ∧
      (∀ i, IsIntegral ℤ (b i)) := by
  let d := finrank ℚ K - 1
  let M := (insert (1:K) S)^d
  obtain ⟨v,hv,hspan,hlin⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ M
  let b := Basis.mk hlin (hspan.trans (span_short_products hs)).ge
  have hm (i) : b i ∈ M := by rw [show b i = v i from Basis.mk_apply ..]; exact hv i
  refine ⟨_,inferInstance,b,?_,?_⟩
  · intro ψ i
    obtain ⟨f,hf,he⟩ := Set.mem_pow_iff_prod.mp (hm i)
    rw [← he, map_prod, norm_prod, Real.exp_nat_mul]
    apply le_trans _ (show (∏ _ : Fin d, Real.exp U) = _ by simp [d]).le
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    rcases Set.mem_insert_iff.mp (hf j) with hj|hj
    · rw [hj,map_one,norm_one]
      exact Real.one_le_exp_iff.mpr hu
    · exact hb _ _ hj
  · intro i
    obtain ⟨f,hf,he⟩ := Set.mem_pow_iff_prod.mp (hm i)
    rw [← he]
    refine IsIntegral.prod _ fun j _ => ?_
    rcases Set.mem_insert_iff.mp (hf j) with hj|hj
    · rw [hj]
      exact isIntegral_one
    · exact hi _ hj

local notation "AA" => AlgebraicNumbers

/-- Generator formulation: the d-1 loss in the original field is
absorbed by B². We never multiply by the degree of the normal closure. -/
theorem RadicalDescent.of_generators {T : Type} (w : T → PowerSeries AA) (l : ℝ)
    (hs : IntermediateField.adjoin ℚ S = ⊤) (hl : 0 ≤ l)
    (hd : finrank ℚ K ≤ 24*B)
    (hb : ∀ ψ : K →+* ℂ, ∀ x ∈ S, ‖ψ x‖ ≤ Real.exp ((B:ℝ)^80*l))
    (hi : ∀ x ∈ S, IsIntegral ℤ x)
    (hc : ∀ j n, PowerSeries.coeff n (w j) ∈ normalClosure ℚ K AA)
    (hw : SeriesStable w) : RadicalDescent w l := by
  obtain ⟨I,_,b,hb',hi'⟩ := small_basis_of_generators hs (by positivity) hb hi
  refine RadicalDescent.of_normalClosure w l K b hl hd ?_ hi' hc hw
  intro ψ j
  apply (hb' ψ j).trans
  apply Real.exp_le_exp.mpr
  have hd' : ((finrank ℚ K - 1:ℕ):ℝ) ≤ (B:ℝ)^2 := by
    exact_mod_cast (Nat.sub_le (finrank ℚ K) 1).trans (hd.trans (by decide : 24*B ≤ B^2))
  exact (mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ (B:ℝ)^80*l)).trans_eq (by ring)

#print axioms RadicalDescent.of_generators

/-- It is enough to realize the finitely many separating jets in the
normal closure of the small specialization field. -/
theorem RadicalDescent.of_generator_jets {T : Type} (w : T → PowerSeries AA) (l : ℝ)
    (hs : IntermediateField.adjoin ℚ S = ⊤) (hl : 0 ≤ l)
    (hd : finrank ℚ K ≤ 24*B)
    (hb : ∀ ψ : K →+* ℂ, ∀ x ∈ S, ‖ψ x‖ ≤ Real.exp ((B:ℝ)^80*l))
    (hi : ∀ x ∈ S, IsIntegral ℤ x) {N : ℕ} (hsep : JetsSeparate w N)
    (hc : ∀ j n, n < N → PowerSeries.coeff n (w j) ∈ normalClosure ℚ K AA)
    (hw : SeriesStable w) : RadicalDescent w l :=
  of_generators w l hs hl hd hb hi
    (fun j => hw.coeff_mem_of_jet _ j N (fun i => hsep i j) (hc j)) hw

#print axioms RadicalDescent.of_generator_jets
end
end Buchi.S4
