import ParameterSmall

/-! The change of basis need not be a parameter of the small-parameter lemma. -/

open Matrix IntermediateField Buchi.S2 Buchi.S4.Window
namespace Buchi.S3.Param

variable {a d : ℕ} {E : Type*} [Field E] [Algebra ℚ E] {t D : E}

theorem parameterBasisOfRepresentatives {y : Fin (a+1) → E}
    (hy : LinearIndependent ℚ y)
    (hr : ∀ i, ∃ p : Polynomial ℚ, p.natDegree ≤ a ∧ y i = Polynomial.aeval t p / D) :
    ∃ P : Matrix (Fin (a+1)) (Fin (a+1)) ℚ,
      P * P⁻¹ = 1 ∧ P⁻¹ * P = 1 ∧ ∀ i, y i = ∑ h, P h i • (t^h.val / D) := by
  choose p hp he using hr
  let P : Matrix (Fin (a+1)) (Fin (a+1)) ℚ := Matrix.of fun h i => (p i).coeff h.val
  have hw (i) : y i = ∑ h, P h i • (t^h.val / D) := by
    rw [he, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (hp i)), Finset.sum_div]
    simp only [P, Matrix.of_apply, Algebra.smul_def, ←mul_div_assoc]
    exact (Fin.sum_univ_eq_sum_range
      (fun j => algebraMap ℚ E ((p i).coeff j) * t ^ j / D) (a+1)).symm
  have hi : LinearIndependent ℚ P.col := by
    apply Fintype.linearIndependent_iff.mpr
    intro x hx
    apply Fintype.linearIndependent_iff.mp hy
    simp only [hw,Algebra.smul_def,Finset.mul_sum,← mul_assoc,← map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul,← map_sum]
    have hz := congrFun hx j
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,Matrix.col_apply] at hz
    rw [hz,map_zero,zero_mul]
  have hdet := (Matrix.isUnit_iff_isUnit_det P).mp (Matrix.linearIndependent_col_iff_isUnit.mp hi)
  exact ⟨P,P.mul_nonsing_inv hdet,P.nonsing_inv_mul hdet,hw⟩

variable {m K : Type*} [Field K] [Algebra ℚ K] [Algebra K E] [IsScalarTower ℚ K E]
  {σ : Type} [DecidableEq σ] {g : σ → E} {l : ℝ}
  {w : Fin (a+1) → MvPolynomial σ ℤ}
  {M : Matrix m (Fin (a+1) × Fin (a+1)) ℚ} {G : Fin 3 → Matrix (Fin (a+1)) (Fin (a+1)) ℤ}

theorem smallParameter_of_representatives (ha : 0 < a) (ha' : a ≤ B)
    (hl : 1 ≤ l) (ht : Transcendental K t) (hD : D ≠ 0)
    (hy : LinearIndependent ℚ (fun i => MvPolynomial.aeval g (w i)))
    (hr : ∀ i, ∃ p : Polynomial ℚ, p.natDegree ≤ a ∧
      MvPolynomial.aeval g (w i) = Polynomial.aeval t p / D)
    (hd : ∀ i, (w i).totalDegree ≤ d)
    (hc : ∀ i, coeffMass (w i) ≤ Real.exp ((B:ℝ)^19*l))
    (hm : ∀ x : Fin (a+1) × Fin (a+1) → ℚ, M *ᵥ x = 0 ↔
      ∑ q, x q • (MvPolynomial.aeval g (w q.1) * MvPolynomial.aeval g (w q.2)) = 0)
    (hg : ∀ i r s, |(G i r s:ℝ)| ≤ Real.exp ((B:ℝ)^27*l))
    (hs : Submodule.span ℚ (Set.range (fun i => (G i).map (Int.castRingHom ℚ))) =
      parameterConjSpace M) :
    ∃ R S : MvPolynomial σ ℤ, R.totalDegree ≤ d ∧ S.totalDegree ≤ d ∧
      coeffMass R ≤ Real.exp ((B:ℝ)^31*l) ∧ coeffMass S ≤ Real.exp ((B:ℝ)^31*l) ∧
      MvPolynomial.aeval g S ≠ 0 ∧
      let r := MvPolynomial.aeval g R / MvPolynomial.aeval g S
      Transcendental K r ∧ K⟮r⟯ = K⟮t⟯ ∧
        ∃ p q : Polynomial ℚ, LieRatio p q ∧ r = Polynomial.aeval t p / Polynomial.aeval t q := by
  obtain ⟨P,hp,hq,hw⟩ := parameterBasisOfRepresentatives hy hr
  exact smallParameter ha ha' (by rw [Fintype.card_fin]; omega) hl ht hD hp hq hw hd hc hm hg hs

#print axioms smallParameter_of_representatives
end Buchi.S3.Param
