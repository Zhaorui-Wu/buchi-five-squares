import SpecializeBudget
open MordellPlaneCurves.Arithmetic.PlaneModel Polynomial IntermediateField
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers

variable {n : ℕ} {l : ℝ} {A : ℤ}

/-- Lower coefficients of A^(n-1) F(ξ,y/A), for an integer leading
coefficient A and lower coefficient polynomials q. -/
def scaledPlane (A : ℤ) (q : Fin n → Polynomial ℤ) (j : Fin n) : Polynomial AA :=
  Polynomial.C ((A:AA)^(n-j.val-1)) * (q j).map (algebraMap ℤ AA)

theorem scaledDegrees (q : Fin n → Polynomial ℤ) (hq : ∀ j, (q j).natDegree ≤ n-j.val) :
    ∀ j, (scaledPlane A q j).natDegree ≤ n-j.val := fun j =>
  (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (hq j))

theorem scaledCoefficients (q : Fin n → Polynomial ℤ) (hn : n ≤ B) (hl : 1 ≤ l)
    (hA : |(A:ℝ)| ≤ Real.exp l) (hq : ∀ j i, |((q j).coeff i:ℝ)| ≤ Real.exp l) :
    Coefficients (scaledPlane A q) l := by
  refine ⟨1,fun j i _ => ?_⟩
  rw [scaledPlane,coeff_C_mul,coeff_map]
  change House ((A:AA)^(n-j.val-1) * ((q j).coeff i:AA)) 1 _
  refine ⟨Nat.one_pos,?_,?_,?_⟩
  · rw [Nat.cast_one]
    exact Real.one_le_exp_iff.mpr (by positivity)
  · rw [Nat.cast_one,one_mul]
    exact ((isIntegral_intCast A).pow _).mul (isIntegral_intCast _)
  intro σ
  rw [map_mul,map_pow,map_intCast,map_intCast,norm_mul,norm_pow,
    Complex.norm_intCast,Complex.norm_intCast]
  apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hA _) (hq j i)
    (abs_nonneg _) (by positivity)).trans
  rw [← pow_succ,← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hl)
  exact_mod_cast (show n-j.val-1+1 ≤ n by omega).trans
    (hn.trans (by decide +kernel : B ≤ B^72))

variable {F : Type} [Field F] [Algebra AA F] {a x : F}

theorem scaledRelation (q : Fin n → Polynomial ℤ) (hn : 0 < n)
    (h : (A:F) * x^n + ∑ j : Fin n, Polynomial.aeval a (q j) * x^j.val = 0) :
    ((A:F)*x)^n + ∑ j : Fin n, Polynomial.aeval a (scaledPlane A q j) *
      ((A:F)*x)^j.val = 0 := by
  have he (j : Fin n) : Polynomial.aeval a ((q j).map (algebraMap ℤ AA)) =
      Polynomial.aeval a (q j) := by
    rw [aeval_def,aeval_def,eval₂_map]
    congr 1
    exact Subsingleton.elim _ _
  have hm := congrArg (fun r => (A:F)^(n-1) * r) h
  simp only [mul_add, Finset.mul_sum,mul_zero] at hm
  rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel hn] at hm
  rw [mul_pow]
  convert hm using 2
  apply Finset.sum_congr rfl
  intro j _
  rw [scaledPlane,map_mul,aeval_C,map_pow,map_intCast,he,mul_pow,mul_mul_mul_comm,← pow_add,
    show n-j.val-1+j.val = n-1 by omega]

theorem scaledGeneration (hA : A ≠ 0) (hg : AA⟮a,x⟯ = ⊤) :
    AA⟮a,(A:F)*x⟯ = ⊤ := by
  let S := AA⟮a,(A:F)*x⟯
  have hn : (A:F) ≠ 0 := by
    rw [← map_intCast (algebraMap AA F)]
    exact (_root_.map_ne_zero _).mpr (Int.cast_ne_zero.mpr hA)
  apply top_unique
  rw [← hg,adjoin_le_iff]
  rintro y (rfl|hy)
  · exact mem_adjoin_pair_left _ _ _
  · rw [Set.mem_singleton_iff] at hy
    subst y
    have hx : (A:F)*x ∈ S := mem_adjoin_pair_right _ _ _
    change x ∈ S
    simpa only [mul_div_cancel_left₀ _ hn] using S.div_mem hx (S.intCast_mem A)

#print axioms scaledRelation
#print axioms scaledGeneration
end Buchi.S4.Window.NF
