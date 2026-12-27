import ParameterSmallBasis
import ParameterSystemBasis

/-! The integral product table suffices. Neither the basis of the three-dimensional
Lie algebra nor the height of a change-of-basis matrix is required as input. -/

open Matrix IntermediateField Buchi.S2 Buchi.S4.Window
namespace Buchi.S3.Param

variable {m n : Type*} [Fintype n] [DecidableEq n] {a d : ℕ}
  {E K : Type*} [Field E] [Field K] [Algebra ℚ K] [Algebra K E] [Algebra ℚ E]
  [IsScalarTower ℚ K E] {t D : E}
  {σ : Type} [DecidableEq σ] {g : σ → E} {l : ℝ}

def HasSmallParameter (K : Type*) [Field K] [Algebra K E] (g : σ → E)
    (t : E) (d : ℕ) (l : ℝ) : Prop :=
  ∃ R S : MvPolynomial σ ℤ, R.totalDegree ≤ d ∧ S.totalDegree ≤ d ∧
    coeffMass R ≤ Real.exp ((B:ℝ)^31*l) ∧ coeffMass S ≤ Real.exp ((B:ℝ)^31*l) ∧
    MvPolynomial.aeval g S ≠ 0 ∧
    let r := MvPolynomial.aeval g R / MvPolynomial.aeval g S
    Transcendental K r ∧ K⟮r⟯ = K⟮t⟯ ∧
      ∃ p q : Polynomial ℚ, LieRatio p q ∧ r = Polynomial.aeval t p / Polynomial.aeval t q

theorem smallParameter_of_table_basis {w : n → MvPolynomial σ ℤ}
    {P : Matrix (Fin (a+1)) n ℚ} {Q : Matrix n (Fin (a+1)) ℚ}
    (M : Matrix m (n × n) ℤ) (ha : 0 < a) (ha' : a ≤ B) (hn : Fintype.card n ≤ B+1)
    (hl : 1 ≤ l) (ht : Transcendental K t) (hD : D ≠ 0)
    (hp : P * Q = 1) (hq : Q * P = 1)
    (hw : ∀ i, MvPolynomial.aeval g (w i) = ∑ h, P h i • (t^h.val / D))
    (hd : ∀ i, (w i).totalDegree ≤ d)
    (hc : ∀ i, coeffMass (w i) ≤ Real.exp ((B:ℝ)^19*l))
    (hm : ∀ x : n × n → ℚ, M.map (Int.castRingHom ℚ) *ᵥ x = 0 ↔
      ∑ q, x q • (MvPolynomial.aeval g (w q.1) * MvPolynomial.aeval g (w q.2)) = 0)
    (hb : ∀ r p, |(M r p:ℝ)| ≤ Real.exp ((B:ℝ)^20*l)) :
    HasSmallParameter K g t d l := by
  have hM := conjTable_of_parameter _ P (fun i => MvPolynomial.aeval g (w i))
    (ht.of_tower_top ℚ) hD hw hm
  obtain ⟨G,hG,hs,_⟩ := parameterSystem_data M P Q (show 8 ≤ B by decide)
    hl hn hb ha hp hq hM
  exact smallParameter ha ha' hn hl ht hD hp hq hw hd hc hm hG hs

theorem smallParameter_of_table {w : Fin (a+1) → MvPolynomial σ ℤ}
    (M : Matrix m (Fin (a+1) × Fin (a+1)) ℤ) (ha : 0 < a) (ha' : a ≤ B)
    (hl : 1 ≤ l) (ht : Transcendental K t) (hD : D ≠ 0)
    (hy : LinearIndependent ℚ (fun i => MvPolynomial.aeval g (w i)))
    (hr : ∀ i, ∃ p : Polynomial ℚ, p.natDegree ≤ a ∧
      MvPolynomial.aeval g (w i) = Polynomial.aeval t p / D)
    (hd : ∀ i, (w i).totalDegree ≤ d)
    (hc : ∀ i, coeffMass (w i) ≤ Real.exp ((B:ℝ)^19*l))
    (hm : ∀ x : Fin (a+1) × Fin (a+1) → ℚ, M.map (Int.castRingHom ℚ) *ᵥ x = 0 ↔
      ∑ q, x q • (MvPolynomial.aeval g (w q.1) * MvPolynomial.aeval g (w q.2)) = 0)
    (hb : ∀ r p, |(M r p:ℝ)| ≤ Real.exp ((B:ℝ)^20*l)) :
    HasSmallParameter K g t d l := by
  obtain ⟨P,hp,hq,hw⟩ := parameterBasisOfRepresentatives hy hr
  exact smallParameter_of_table_basis M ha ha' (by rw [Fintype.card_fin]; omega)
    hl ht hD hp hq hw hd hc hm hb

#print axioms smallParameter_of_table
end Buchi.S3.Param
