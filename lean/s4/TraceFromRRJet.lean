import TraceFromRRDivisor

open NumberField MordellPlaneCurves.AbcStatement
open PowerSeries (coeff coeff_one coeff_X_pow_mul')
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {z y : PowerSeries K} {U V : ℝ}

/-- One simultaneous majorant for all coefficients up to the required
truncation. The coefficient field need not be the field of definition. -/
def Jet (z : PowerSeries K) (k : ℕ) (U : ℝ) : Prop :=
  ∃ u : Place K → ℝ, Effective u U ∧ ∀ p r, r ≤ k → v p (coeff r z) ≤ u p

theorem Jet.mul (hz : Jet z k U) (hy : Jet y k V) :
    Jet (z*y) k ((k:ℝ)+1+(U+V)) := by
  obtain ⟨u,hu,hz⟩ := hz
  obtain ⟨w,hw,hy⟩ := hy
  exact ⟨_,(effectiveConv k).mul (hu.mul hw),fun p => convBound p (hz p) (hy p)⟩

theorem Jet.one {Y : ℝ} (hy : 0 ≤ Y) : Jet (1 : PowerSeries K) k Y := by
  refine ⟨fun _ => 1,⟨fun _ => le_rfl,fun s => by simpa using hy⟩,?_⟩
  intro p r _
  rw [coeff_one]
  split <;> simp

theorem Jet.pow (hz : Jet z k U) (i : ℕ) :
    Jet (z^i) k ((i:ℝ)*((k:ℝ)+1+U)) := by
  induction i with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul]; exact Jet.one le_rfl
  | succ i ih =>
    rw [pow_succ]
    convert ih.mul hz using 1
    push_cast
    ring

/-- The shift at infinity can be arbitrarily large. It removes terms
without incurring any convolution cost. -/
theorem Jet.shiftHeight (hz : Jet z k U) (s r : ℕ) (hr : r ≤ k) :
    absoluteLogHeight (coeff r (PowerSeries.X^s * z)) ≤ U := by
  obtain ⟨u,hu,hz⟩ := hz
  apply hu.height
  intro p
  rw [coeff_X_pow_mul']
  split
  · exact hz p _ ((Nat.sub_le _ _).trans hr)
  · rw [map_zero]
    exact zero_le_one.trans (hu.one p)

theorem Jet.coordinate (x : K) {e : ℕ} (he : 0 < e) (hx : absoluteLogHeight x ≤ U) :
    Jet (PowerSeries.C x + PowerSeries.X^e) k U := by
  refine ⟨_,effectiveScalar x hx,fun p r _ => ?_⟩
  rw [map_add,PowerSeries.coeff_C,PowerSeries.coeff_X_pow]
  by_cases h : r = 0
  · subst r
    simp [he.ne]
  simp only [h,↓reduceIte,zero_add]
  split
  · rw [map_one]
    exact le_max_left _ _
  · rw [map_zero]
    exact zero_le_one.trans (le_max_left _ _)

/-- Common majorants A' and A as in the Puiseux coefficient estimate;
here it suffices to use the weaker exponent r instead of r/e. -/
theorem Jet.of_geometric {u w : Place K → ℝ} (hu : Effective u U) (hw : Effective w V)
    (hy : ∀ p r, r ≤ k → v p (coeff r y) ≤ u p * w p ^ r) :
    Jet y k (U+k*V) := by
  refine ⟨_,hu.mul (hw.pow k),fun p r hr => (hy p r hr).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hw.one p) hr)
    (zero_le_one.trans (hu.one p))

#print axioms Jet.pow
#print axioms Jet.shiftHeight
#print axioms Jet.coordinate
#print axioms Jet.of_geometric
end Buchi.S4.Window.NF.RR
