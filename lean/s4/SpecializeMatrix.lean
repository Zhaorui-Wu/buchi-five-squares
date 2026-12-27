import SpecializeDet
import SpecializeSamples
open MordellPlaneCurves.Arithmetic.PlaneModel Polynomial Module
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers

variable {n : ℕ} {l : ℝ}

private theorem matrixBudget (hn : n ≤ B) (hl : 1 ≤ l) :
    (Fintype.card (Fin n × Fin n × Fin (B^4+1)):ℝ) *
      (((24*B:ℕ):ℝ) * ((B:ℝ)^40*l)) ≤ (B:ℝ)^50*l := by
  simp only [Fintype.card_prod,Fintype.card_fin,← mul_assoc _ _ l]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hl)
  exact_mod_cast (Nat.mul_le_mul_right (24*B*B^40)
    (Nat.mul_le_mul hn (Nat.mul_le_mul_right (B^4+1) hn))).trans
    (by decide +kernel : B*(B*(B^4+1))*(24*B*B^40) ≤ B^50)

private theorem minorBudget (hn : n ≤ B) (hl : 1 ≤ l) (j : Fin n) :
    2 * (((n-j.val:ℕ):ℝ) * ((B:ℝ)^50*l+(((B^4:ℕ):ℝ)+1)) +
      ((n-j.val:ℕ):ℝ)*(n-j.val:ℕ) + n) ≤ (B:ℝ)^60*l := by
  have h : 2 * ((B:ℝ) * ((B:ℝ)^50+(((B^4:ℕ):ℝ)+1)) + (B:ℝ)*B + B) ≤ (B:ℝ)^60 := by
    exact_mod_cast (by decide +kernel : 2*(B*(B^50+(B^4+1))+B*B+B) ≤ B^60)
  have hj : ((n-j.val:ℕ):ℝ) ≤ B := Nat.cast_le.mpr ((Nat.sub_le _ _).trans hn)
  apply le_trans _ (mul_le_mul_of_nonneg_right h (zero_le_one.trans hl))
  rw [mul_assoc 2 _ l,add_mul,add_mul,mul_assoc (B:ℝ) (_+_) l,add_mul]
  have h₁ := le_mul_of_one_le_right (show 0 ≤ (((B^4:ℕ):ℝ)+1) by positivity) hl
  have h₂ := le_mul_of_one_le_right (show 0 ≤ (B:ℝ)*B by positivity) hl
  have h₃ := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) B) hl
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul hj (add_le_add le_rfl h₁) (by positivity) (by positivity))
      ((mul_le_mul hj hj (by positivity) (by positivity)).trans h₂)) ((Nat.cast_le.mpr hn).trans h₃))
    (by positivity)

variable {E : IntermediateField ℚ AA} [NumberField E]

def overAA (M : Matrix (Fin n) (Fin n) (Polynomial E)) :=
  M.map (mapRingHom E.val.toRingHom)

theorem smallCharpoly (M : Matrix (Fin n) (Fin n) (Polynomial E))
    (hE : finrank ℚ E ≤ 24*B) (hn : n ≤ B) (hl : 1 ≤ l)
    (hk : ∀ i j, (M i j).natDegree ≤ B^4)
    (hc : ∀ i j r, r ≤ B^4 →
      MordellPlaneCurves.AbcStatement.absoluteLogHeight ((M i j).coeff r) ≤ (B:ℝ)^40*l)
    (j : Fin n) (r : ℕ) : Small (((overAA M).charpoly.coeff j.val).coeff r)
      (24*B) ((B:ℝ)^60*l) := by
  let f := fun i : Fin n × Fin n × Fin (B^4+1) =>
    ((overAA M i.1 i.2.1).coeff i.2.2.val)
  have hs (i) : Small (f i) (24*B) ((B:ℝ)^40*l) := by
    refine ⟨E,‹_›,(M i.1 i.2.1).coeff i.2.2.val,?_,hE,hc _ _ _ (Nat.le_of_lt_succ i.2.2.isLt)⟩
    simp [f,overAA]
  obtain ⟨d,hd⟩ := commonDenominator f hs (by positivity) (matrixBudget hn hl)
  have hk' (i j) : (overAA M i j).natDegree ≤ B^4 := natDegree_map_le.trans (hk i j)
  have hh (i j) : PolyHouse (overAA M i j) d ((B:ℝ)^50*l) := by
    intro t
    by_cases ht : t ≤ B^4
    · exact hd (i,j,⟨t,Nat.lt_succ_of_le ht⟩)
    rw [coeff_eq_zero_of_natDegree_lt ((hk' i j).trans_lt (lt_of_not_ge ht))]
    exact (hd (i,j,0)).zeroLike
  let y := (M.charpoly.coeff j.val).coeff r
  have he : (y:AA) = ((overAA M).charpoly.coeff j.val).coeff r := by
    rw [overAA, Matrix.charpoly_map, coeff_map]
    simp [y]
  refine ⟨E,‹_›,y,he,hE,?_⟩
  apply ((charpolyHouse (overAA M) hh hk' j r).scalar E y he).trans
  rw [← two_mul]
  exact minorBudget hn hl j

variable {F : Type} [Field F] [Algebra AA F]

/-- Sufficient base-curve input for the marked height reduction: a
nonzero vector of generators with a small polynomial action of f over a
number field. A matrix for multiplication by Δ f only, before clearing
the discriminant from its characteristic equation, does not suffice. -/
theorem markedNormOfMatrix {a f : F} {u b : AA} {D : Mark AA F}
    (ha : Small D.a (24*B) ((B:ℝ)^70*l))
    (hx : D.x = algebraMap AA F u * f + algebraMap AA F b)
    (hu : Small u (24*B) ((B:ℝ)^70*l)) (hb : Small b (24*B) ((B:ℝ)^70*l))
    (M : Matrix (Fin n) (Fin n) (Polynomial E))
    (hE : finrank ℚ E ≤ 24*B) (hn : n ≤ B) (hl : 1 ≤ l)
    (hk : ∀ i j, (M i j).natDegree ≤ B^4)
    (hc : ∀ i j r, r ≤ B^4 →
      MordellPlaneCurves.AbcStatement.absoluteLogHeight ((M i j).coeff r) ≤ (B:ℝ)^40*l)
    (v : Fin n → F) (hv : ∃ i, v i ≠ 0)
    (hm : ∀ i, f * v i = ∑ j, Polynomial.aeval a (overAA M i j) * v j) :
    MarkedNorm a D l := by
  refine ⟨ha,f,u,b,n,fun j => (overAA M).charpoly.coeff j.val,hx,hu,hb,hn,?_,
    fun j i _ => smallCharpoly M hE hn hl hk hc j i,monicFromMultiplication a f _ v hv hm⟩
  intro j
  have hk' (i j) : (overAA M i j).natDegree ≤ B^4 := natDegree_map_le.trans (hk i j)
  exact (degreeCharpoly (overAA M) hk' j).trans
    ((Nat.mul_le_mul_right (B^4) ((Nat.sub_le _ _).trans hn)).trans
      (by decide +kernel : B*B^4 ≤ B^5))

#print axioms markedNormOfMatrix
end Buchi.S4.Window.NF
