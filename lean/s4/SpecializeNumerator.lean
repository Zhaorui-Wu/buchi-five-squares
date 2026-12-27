import SpecializeMatrix
open Polynomial NumberField Module MordellPlaneCurves.AbcStatement
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} [NumberField E] {n : ℕ} {l : ℝ}

/-- Before dividing out a discriminant one needs a single denominator for
the whole coefficient polynomial, not separate estimates for its entries. -/
theorem numeratorHouse (M : Matrix (Fin n) (Fin n) (Polynomial E))
    (hE : finrank ℚ E ≤ 24*B) (hn : n ≤ B) (hl : 1 ≤ l)
    (hk : ∀ i j, (M i j).natDegree ≤ B^4)
    (hc : ∀ i j r, r ≤ B^4 → absoluteLogHeight ((M i j).coeff r) ≤ (B:ℝ)^40*l)
    (j : Fin n) :
    ∃ d, ∀ i, House (((M.charpoly.coeff j.val).coeff i):AA) d ((B:ℝ)^53*l) := by
  let f := fun i : Fin n × Fin n × Fin (B^4+1) =>
    ((overAA M i.1 i.2.1).coeff i.2.2.val)
  have hs (i) : Small (f i) (24*B) ((B:ℝ)^40*l) := by
    refine ⟨E,‹_›,(M i.1 i.2.1).coeff i.2.2.val,?_,hE,hc _ _ _ (Nat.le_of_lt_succ i.2.2.isLt)⟩
    simp [f,overAA]
  have hbudget : (Fintype.card (Fin n × Fin n × Fin (B^4+1)):ℝ) *
      (((24*B:ℕ):ℝ) * ((B:ℝ)^40*l)) ≤ (B:ℝ)^50*l := by
    simp only [Fintype.card_prod,Fintype.card_fin,← mul_assoc _ _ l]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hl)
    exact_mod_cast (Nat.mul_le_mul_right (24*B*B^40)
      (Nat.mul_le_mul hn (Nat.mul_le_mul_right (B^4+1) hn))).trans
      (by decide +kernel : B*(B*(B^4+1))*(24*B*B^40) ≤ B^50)
  obtain ⟨d,hd⟩ := commonDenominator f hs (by positivity) hbudget
  have hk' (i j) : (overAA M i j).natDegree ≤ B^4 := natDegree_map_le.trans (hk i j)
  have hh (i j) : PolyHouse (overAA M i j) d ((B:ℝ)^50*l) := by
    intro t
    by_cases ht : t ≤ B^4
    · exact hd (i,j,⟨t,Nat.lt_succ_of_le ht⟩)
    rw [coeff_eq_zero_of_natDegree_lt ((hk' i j).trans_lt (lt_of_not_ge ht))]
    exact (hd (i,j,0)).zeroLike
  refine ⟨d^(n-j.val),fun i => ?_⟩
  have he : (((M.charpoly.coeff j.val).coeff i):AA) =
      ((overAA M).charpoly.coeff j.val).coeff i := by
    rw [overAA, Matrix.charpoly_map, coeff_map]
    simp
  rw [he]
  apply (charpolyHouse (overAA M) hh hk' j i).mono
  have hj : ((n-j.val:ℕ):ℝ) ≤ B := Nat.cast_le.mpr ((Nat.sub_le n j.val).trans hn)
  have h₀ : (B:ℝ) * (B:ℝ)^50 + ((B:ℝ)*(((B^4:ℕ):ℝ)+1)+(B:ℝ)*B+B) ≤ (B:ℝ)^53 := by
    exact_mod_cast (by decide +kernel : B*B^50+(B*(B^4+1)+B*B+B) ≤ B^53)
  have h₁ := mul_le_mul hj (le_refl ((B:ℝ)^50*l+(((B^4:ℕ):ℝ)+1)))
    (by positivity) (by positivity)
  have h₂ := le_mul_of_one_le_right
    (show 0 ≤ (B:ℝ)*(((B^4:ℕ):ℝ)+1)+(B:ℝ)*B+B by positivity) hl
  linarith only [h₁,h₂,mul_le_mul hj hj (by positivity) (by positivity),
    (show (n:ℝ) ≤ B from Nat.cast_le.mpr hn),mul_le_mul_of_nonneg_right h₀ (zero_le_one.trans hl)]

#print axioms numeratorHouse
end Buchi.S4.Window.NF
