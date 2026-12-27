import PlaceNumberField
open NumberField Module
noncomputable section
namespace Buchi.S4.Window.NF

variable {K : Type} [Field K] [NumberField K] {A : Type} [Fintype A]

def localMax (x : Option A → K) (v : AbsoluteValue K ℝ) : ℝ := ⨆ i, v (x i)

theorem le_localMax (x : Option A → K) (v : AbsoluteValue K ℝ) (i : Option A) :
    v (x i) ≤ localMax x v :=
  le_ciSup (Set.finite_range (fun j => v (x j))).bddAbove i

theorem one_le_localMax {x : Option A → K} (hx : x none = 1) (v : AbsoluteValue K ℝ) :
    1 ≤ localMax x v := by
  simpa only [hx, map_one] using le_localMax x v none

/-- Affine height of a tuple, with the constant coordinate at none. -/
theorem tupleHeight {x : Option A → K} (hx : x none = 1) {s : Finset (FinitePlace K)}
    (hs : ∀ i, support (x i) ⊆ (s : Set (FinitePlace K))) :
    ∑ p ∈ packet s, weight p * Real.log (localMax x (v p)) =
    Height.logHeight x / finrank ℚ K := by
  have xn : x ≠ 0 := fun h => one_ne_zero (hx.symm.trans (congrFun h none))
  have hp (v : AbsoluteValue K ℝ) : localMax x v ≠ 0 :=
    (zero_lt_one.trans_le (one_le_localMax hx v)).ne'
  have hsup : Function.mulSupport (fun p : FinitePlace K => localMax x p.val) ⊆
      (s : Set (FinitePlace K)) := by
    intro p h
    by_contra hn
    apply h
    refine le_antisymm (ciSup_le fun i => ?_) (one_le_localMax hx _)
    by_cases hi : x i = 0
    · simp [hi]
    · exact le_of_eq (Classical.byContradiction fun he => hn (hs i ⟨hi,he⟩))
  rw [sum_packet s (fun a => Real.log (localMax x a)),
    Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq xn]
  change _ = Real.log ((∏ p : InfinitePlace K, localMax x p.val ^ p.mult) *
    ∏ᶠ p : FinitePlace K, localMax x p.val) / _
  rw [finprod_eq_prod_of_mulSupport_subset _ hsup,
    Real.log_mul (Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (hp p.val))
      (Finset.prod_ne_zero_iff.mpr fun p _ => hp p.val),
    Real.log_prod (fun p _ => pow_ne_zero _ (hp p.val)),
    Real.log_prod (fun p _ => hp p.val)]
  simp only [Real.log_pow]

#print axioms tupleHeight
end Buchi.S4.Window.NF
