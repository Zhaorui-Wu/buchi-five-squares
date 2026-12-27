import ParameterConjBasis
import ParameterRatioEval
import ParamPrimitiveCasselsCost

/-! Extracting small integral polynomials from columns in the known basis. -/
open Matrix Buchi.S2 Buchi.S4.Window
noncomputable section
namespace Buchi.S3.Param

variable {n : Type*} [Fintype n] [DecidableEq n] {a d : ℕ} {σ : Type} [DecidableEq σ]
  {w : n → MvPolynomial σ ℤ} {T : Matrix n n ℤ} {l : ℝ}

def paramColumn (w : n → MvPolynomial σ ℤ) (T : Matrix n n ℤ) (k : ℕ) (j : n) :
    MvPolynomial σ ℤ := ∑ i, MvPolynomial.C ((T^k) i j) * w i

omit [DecidableEq σ] in
theorem paramColumn_degree (hw : ∀ i, (w i).totalDegree ≤ d) (k : ℕ) (j : n) :
    (paramColumn w T k j).totalDegree ≤ d := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C,zero_add]
  exact hw i

theorem paramColumn_mass (hl : 1 ≤ l) (hn : Fintype.card n ≤ B+1)
    (ht : ∀ i j, |(T i j:ℝ)| ≤ Real.exp ((B:ℝ)^29*l))
    (hw : ∀ i, coeffMass (w i) ≤ Real.exp ((B:ℝ)^19*l))
    {k : ℕ} (hk : k ≤ B) (j : n) :
    coeffMass (paramColumn w T k j) ≤ Real.exp ((B:ℝ)^31*l) :=
  tracePowerCost hl hn ht hw hk j

variable {E : Type*} [Field E] [Algebra ℚ E] {g : σ → E} {t D : E}
  {P : Matrix (Fin (a+1)) n ℚ}

omit [DecidableEq σ] in
theorem paramColumn_eval
    (hw : ∀ i, MvPolynomial.aeval g (w i) = ∑ h, P h i • (t^h.val / D))
    (T : Matrix n n ℤ) (k : ℕ) (j : n) :
    MvPolynomial.aeval g (paramColumn w T k j) =
      Polynomial.aeval t (liePoly ((P * (T.map (Int.castRingHom ℚ))^k).col j)) / D := by
  have hm : (T.map (Int.castRingHom ℚ))^k = (T^k).map (Int.castRingHom ℚ) :=
    (map_pow (Int.castRingHom ℚ).mapMatrix T k).symm
  rw [hm, paramColumn, map_sum, aeval_liePoly]
  simp only [map_mul,eq_intCast,hw,Finset.mul_sum,Algebra.smul_def,
    Matrix.col_apply, Matrix.mul_apply, Matrix.map_apply, map_sum,Int.coe_castRingHom,
    map_intCast,Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => ?_
  ring

variable {m : Type*} {M : Matrix m (n × n) ℚ}
  {Q : Matrix n (Fin (a+1)) ℚ} {G : Fin 3 → Matrix n n ℤ}

theorem smallRatio (ha : 0 < a)
    (hp : P * Q = 1) (hq : Q * P = 1) (hm : ConjTable M P)
    (hl : 1 ≤ l) (hn : Fintype.card n ≤ B+1)
    (hg : ∀ i r s, |(G i r s:ℝ)| ≤ Real.exp ((B:ℝ)^27*l))
    (hs : Submodule.span ℚ (Set.range (fun i => (G i).map (Int.castRingHom ℚ))) =
      parameterConjSpace M) :
    ∃ (T : Matrix n n ℤ) (j : n), (∀ r s, |(T r s:ℝ)| ≤ Real.exp ((B:ℝ)^29*l)) ∧
      LieRatio (liePoly ((P * (T.map (Int.castRingHom ℚ))^(a-1)).col j))
        (liePoly ((P * (T.map (Int.castRingHom ℚ))^a).col j)) := by
  obtain ⟨hd,hx⟩ := parameterConj_dimension M P Q ha hp hq hm
  obtain ⟨T,hT,ht,hz,hb⟩ := traceSpaceCost hl hn hg hs hd hx
  obtain ⟨b,c,e,he⟩ := parameterConj_classify M P Q hp hq hm hT
  obtain ⟨j,hj⟩ := lie_ratio_basis ha P Q _ hp hq he ht hz
  exact ⟨T,j,hb,hj⟩

#print axioms paramColumn_eval
#print axioms smallRatio
end Buchi.S3.Param
