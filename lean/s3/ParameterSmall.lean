import ParameterSmallColumn

/-! Recovering a low-height generator in the actual plane coordinates. -/

open Matrix IntermediateField Buchi.S2 Buchi.S4.Window
noncomputable section
namespace Buchi.S3.Param

variable {m n : Type*} [Fintype n] [DecidableEq n] {a d : ℕ} {σ : Type} [DecidableEq σ]
  {w : n → MvPolynomial σ ℤ} {l : ℝ}
  {E K : Type*} [Field K] [Field E] [Algebra ℚ K] [Algebra K E] [Algebra ℚ E]
  [IsScalarTower ℚ K E] {g : σ → E} {t D : E}
  {P : Matrix (Fin (a+1)) n ℚ} {Q : Matrix n (Fin (a+1)) ℚ}
  {M : Matrix m (n × n) ℚ} {G : Fin 3 → Matrix n n ℤ}

theorem smallParameter (ha : 0 < a) (ha' : a ≤ B) (hn : Fintype.card n ≤ B+1)
    (hl : 1 ≤ l) (ht : Transcendental K t) (hD : D ≠ 0)
    (hp : P * Q = 1) (hq : Q * P = 1)
    (hw : ∀ i, MvPolynomial.aeval g (w i) = ∑ h, P h i • (t^h.val / D))
    (hd : ∀ i, (w i).totalDegree ≤ d)
    (hc : ∀ i, coeffMass (w i) ≤ Real.exp ((B:ℝ)^19*l))
    (hm : ∀ x : n × n → ℚ, M *ᵥ x = 0 ↔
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
  have ht' := ht.of_tower_top ℚ
  have hM := conjTable_of_parameter M P (fun i => MvPolynomial.aeval g (w i)) ht' hD hw hm
  obtain ⟨T,j,hT,hr⟩ := smallRatio ha hp hq hM hl hn hg hs
  refine ⟨paramColumn w T (a-1) j,paramColumn w T a j,
    paramColumn_degree hd _ _,paramColumn_degree hd _ _,
    paramColumn_mass hl hn hT hc ((Nat.sub_le a 1).trans ha') _,
    paramColumn_mass hl hn hT hc ha' _,?_,?_⟩
  · rw [paramColumn_eval hw]
    exact div_ne_zero (hr.eval ht').1 hD
  · dsimp only
    rw [paramColumn_eval hw,paramColumn_eval hw,div_div_div_cancel_right₀ hD]
    have h := hr.generator_over ht
    exact ⟨h.1,h.2,_,_,hr,rfl⟩

#print axioms smallParameter
end Buchi.S3.Param
