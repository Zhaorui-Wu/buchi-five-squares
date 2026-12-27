import GermBasisDet
import GermEven

/-! An integral vector-space basis stays small in a quadratic step.
The cost is at most 2U + [K:ℚ] + 2 + log N D when the bad primes
are covered by a nonzero ideal D. -/
open NumberField Module IsDedekindDomain
namespace Buchi.S4
noncomputable section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

def SmallIntegralBasis (K : Type) [Field K] [NumberField K] (U : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (e : Basis I ℚ K),
    (∀ ψ : K →+* ℂ, ∀ i, ‖ψ (e i)‖ ≤ Real.exp U) ∧
    ∀ i, IsIntegral ℤ (e i)

theorem SmallIntegralBasis.mono {U W : ℝ} (h : SmallIntegralBasis K U) (huw : U ≤ W) :
    SmallIntegralBasis K W := by
  obtain ⟨I,fi,e,he,hi⟩ := h
  exact ⟨I,fi,e,fun ψ i => (he ψ i).trans (Real.exp_le_exp.mpr huw),hi⟩

theorem SmallIntegralBasis.scale {U W : ℝ} (h : SmallIntegralBasis K U)
    (b : 𝓞 K) (hb : b ≠ 0) (D : Ideal (𝓞 K)) (hD : D ≠ ⊥)
    (he : ∀ p : HeightOneSpectrum (𝓞 K), ¬D ≤ p.asIdeal →
      Even (multiplicity p.asIdeal (Ideal.span {b})))
    (hw : 0 ≤ W) (hn : Real.log (Ideal.absNorm D:ℝ) ≤ W) :
    ∃ c : K, c ≠ 0 ∧ IsIntegral ℤ (c^2*b) ∧
      ∀ ψ : K →+* ℂ, ‖ψ (c^2*b)‖ ≤ Real.exp (U + finrank ℚ K + 2 + W)^2 := by
  obtain ⟨I,_,e,he',hi⟩ := h
  refine scale_of_even b hb D hD he _ (Real.exp_pos _) ?_
  let n := finrank ℚ K
  have hp : 0 < n := finrank_pos
  have hn₀ : 0 < (Ideal.absNorm D:ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hD))
  have hs : Real.sqrt (Ideal.absNorm D:ℝ) ≤ Real.exp W ^ n := by
    refine le_trans ?_ (le_self_pow₀ (Real.one_le_exp_iff.mpr hw) hp.ne')
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,((Real.log_le_iff_le_exp hn₀).mp hn).trans
      (le_self_pow₀ (Real.one_le_exp_iff.mpr hw) (by decide))⟩
  have hf : (n.factorial:ℝ) ≤ Real.exp n ^ n := by
    apply (Nat.cast_le.mpr (Nat.factorial_le_pow n)).trans
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (n:ℝ)]) _
  have hq : (2:ℝ)^n < Real.exp 2 ^ n := pow_lt_pow_left₀
    (by linarith [Real.add_one_le_exp (2:ℝ)]) (by norm_num) hp.ne'
  calc
    _ ≤ (2:ℝ)^n * (Real.exp n ^ n * Real.exp U ^ n) * Real.exp W ^ n := by
      have hd := (discr_of_small_basis e hi he').trans
        (mul_le_mul_of_nonneg_right hf (pow_nonneg (Real.exp_pos U).le n))
      gcongr
    _ < Real.exp 2 ^ n * (Real.exp n ^ n * Real.exp U ^ n) * Real.exp W ^ n := by
      gcongr
    _ = _ := by
      change _ = Real.exp (U + n + 2 + W)^n
      simp only [Real.exp_add,mul_pow]
      ring

variable [Algebra K L]

private theorem quad_repr (r y : L) (b c : K) (hr : r^2 = algebraMap K L b)
    (hc : c ≠ 0) (hcy : r = algebraMap K L c * y)
    (hg : IntermediateField.adjoin K {y} = ⊤) (x : L) :
    ∃ u v : K, x = algebraMap K L u + r * algebraMap K L v := by
  have ha : Algebra.adjoin K {y} = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun _ _ => Algebra.IsAlgebraic.isAlgebraic _)).mp hg
  refine Algebra.adjoin_induction
    (p := fun z _ => ∃ u v : K, z = algebraMap K L u + r * algebraMap K L v)
    ?_ ?_ ?_ ?_ (show x ∈ Algebra.adjoin K {y} by rw [ha]; trivial)
  · rintro z (rfl : z = y)
    refine ⟨0,c⁻¹,?_⟩
    rw [hcy,map_zero,zero_add,mul_comm _ z,mul_assoc,← map_mul,mul_inv_cancel₀ hc,
      map_one,mul_one]
  · intro a
    exact ⟨a,0,by simp⟩
  · rintro _ _ _ _ ⟨u,v,rfl⟩ ⟨s,t,rfl⟩
    exact ⟨u+s,v+t,by simp only [map_add]; ring⟩
  · rintro _ _ _ _ ⟨u,v,rfl⟩ ⟨s,t,rfl⟩
    refine ⟨u*s+b*v*t,u*t+v*s,?_⟩
    simp only [map_add,map_mul,← hr]
    ring

private theorem quad_span {I : Type} (e : Basis I ℚ K) (r y : L) (b c : K)
    (hr : r^2 = algebraMap K L b) (hc : c ≠ 0) (hcy : r = algebraMap K L c * y)
    (hg : IntermediateField.adjoin K {y} = ⊤) :
    Submodule.span ℚ (Set.range fun p : Bool × I =>
      (if p.1 then r else 1) * algebraMap K L (e p.2)) = ⊤ := by
  let V := Submodule.span ℚ (Set.range fun p : Bool × I =>
      (if p.1 then r else 1) * algebraMap K L (e p.2))
  have hm (t : Bool) (a : K) : (if t then r else 1) * algebraMap K L a ∈ V := by
    have ha : a ∈ Submodule.span ℚ (Set.range e) := by rw [e.span_eq]; trivial
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact Submodule.subset_span ⟨(t,i),rfl⟩
    | zero => simp
    | add z w _ _ hz hw => rw [map_add,mul_add]; exact V.add_mem hz hw
    | smul u z _ hz =>
      rw [map_rat_smul, mul_smul_comm]
      exact V.smul_mem u hz
  apply top_unique
  intro x _
  obtain ⟨u,v,hx⟩ := quad_repr r y b c hr hc hcy hg x
  rw [hx]
  exact V.add_mem (by simpa using hm false u) (hm true v)

theorem SmallIntegralBasis.quadratic {U W : ℝ} (h : SmallIntegralBasis K U)
    (b : 𝓞 K) (hb : b ≠ 0) (D : Ideal (𝓞 K)) (hD : D ≠ ⊥)
    (he : ∀ p : HeightOneSpectrum (𝓞 K), ¬D ≤ p.asIdeal →
      Even (multiplicity p.asIdeal (Ideal.span {b})))
    (hu : 0 ≤ U) (hw : 0 ≤ W) (hn : Real.log (Ideal.absNorm D:ℝ) ≤ W)
    (y : L) (hy : y^2 = algebraMap K L (b:K))
    (hg : IntermediateField.adjoin K {y} = ⊤) :
    SmallIntegralBasis L (2*U + finrank ℚ K + 2 + W) := by
  obtain ⟨c,hc,hi,he'⟩ := h.scale b hb D hD he hw hn
  obtain ⟨I,_,e,he₀,hi₀⟩ := h
  let r := algebraMap K L c * y
  have hr : r^2 = algebraMap K L (c^2*b) := by
    unfold r
    rw [mul_pow,hy,map_mul,map_pow]
  have hr' : IsIntegral ℤ r := by
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    rw [hr]
    exact hi.map (IsScalarTower.toAlgHom ℚ K L)
  have hr₀ (ψ : L →+* ℂ) : ‖ψ r‖ ≤ Real.exp (U + finrank ℚ K + 2 + W) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
    rw [← norm_pow,← map_pow,hr]
    exact he' (ψ.comp (algebraMap K L))
  let S := Set.range fun p : Bool × I => (if p.1 then r else 1) * algebraMap K L (e p.2)
  obtain ⟨v,hv,hspan,hlin⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  let a := Basis.mk hlin (hspan.trans (quad_span e r y _ c hr hc rfl hg)).ge
  have ha (i) : a i ∈ S := by rw [show a i = v i from Basis.mk_apply ..]; exact hv i
  refine ⟨_,inferInstance,a,?_,?_⟩
  · intro ψ i
    obtain ⟨⟨t,j⟩,ht⟩ := ha i
    rw [← ht,map_mul,norm_mul]
    refine (mul_le_mul ?_ (he₀ (ψ.comp (algebraMap K L)) j) (norm_nonneg _)
      (Real.exp_pos (U + finrank ℚ K + 2 + W)).le).trans_eq ?_
    · cases t
      · simpa using (Real.one_le_exp_iff.mpr
          (by positivity : 0 ≤ U + finrank ℚ K + 2 + W))
      · exact hr₀ _
    · rw [← Real.exp_add]
      congr 1
      ring
  · intro i
    obtain ⟨⟨t,j⟩,ht⟩ := ha i
    rw [← ht]
    refine IsIntegral.mul ?_ ((hi₀ j).map (IsScalarTower.toAlgHom ℚ K L))
    cases t
    · exact isIntegral_one
    · exact hr'

#print axioms SmallIntegralBasis.quadratic
end
end Buchi.S4
