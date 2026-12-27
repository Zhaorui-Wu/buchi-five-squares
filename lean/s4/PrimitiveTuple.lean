import PlaceVector
open NumberField Module MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF
variable {K A T : Type} [Field K] [NumberField K] [Fintype A] [Fintype T]

def affine (g : A → K) (i : Option A) := i.elim 1 g

def tuple (g : A → K) := Height.logHeight (affine g) / finrank ℚ K

/-- Height bound for a family of subproducts and square roots of subproducts.
Each input scalar is charged only once regardless of the output size. -/
theorem tupleEnvelope (f : A → K) (g : T → K)
    (h : ∀ V : AbsoluteValue K ℝ, ∀ t, V (g t) ≤ ∏ i, max 1 (V (f i))) :
    tuple g ≤ ∑ i, absoluteLogHeight (f i) := by
  classical
  obtain ⟨s,_,_,hs⟩ := cover (Sum.elim f (affine g)) 0 0
  have he : affine g none = 1 := rfl
  unfold tuple
  rw [← tupleHeight he (fun i => hs (.inr i))]
  have hv (i : A) := height (f i) (s := s) (hs (.inl i))
  simp_rw [← hv]
  rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
  refine Finset.sum_le_sum fun p _ => ?_
  have hp : localMax (affine g) (v p) ≤ ∏ i, max 1 (v p (f i)) := by
    apply ciSup_le
    rintro (_|t)
    · rw [he,map_one]
      exact Finset.one_le_prod₀ fun i _ => le_max_left _ _
    · exact h _ t
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg p)
  rw [← Real.log_prod (fun i _ => (zero_lt_one.trans_le (le_max_left (1:ℝ) (v p (f i)))).ne')]
  exact Real.log_le_log (zero_lt_one.trans_le (one_le_localMax he _)) hp

/-- Multiplying a vector of source values by a whole conjugate basis
costs just the sum of the two vector heights. -/
theorem tupleMultiply (f : A → K) (g : T → K) :
    tuple (fun p : A × T => g p.2 * f p.1) ≤ tuple g + tuple f := by
  let r : Option (A × T) → Option T × Option A :=
    fun p => p.elim (none,none) (fun i => (some i.2,some i.1))
  have h (e : A → K) : affine e ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have hg : affine g ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have he : affine (fun p : A × T => g p.2 * f p.1) =
      (fun i : Option T × Option A => affine g i.1 * affine f i.2) ∘ r := by
    funext p
    cases p <;> simp [affine,r]
  unfold tuple
  rw [he,← add_div,← Height.logHeight_fun_mul_eq hg (h f)]
  exact div_le_div_of_nonneg_right (Height.logHeight_comp_le _ _) (by positivity)

#print axioms tupleEnvelope
#print axioms tupleMultiply
end Buchi.S4.Window.NF
