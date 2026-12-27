import TraceFromRRTaylor
import TraceFromRRPuiseux

open NumberField Polynomial MordellPlaneCurves.AbcStatement MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
variable {K I : Type} [Field K] [NumberField K] [Fintype I] {Y : ℝ}

/-- One common majorant gives the height of the whole affine coefficient
vector at once; no additional factor equal to its length is incurred. -/
theorem Effective.tuple_le {u : Place K → ℝ} (hu : Effective u Y)
    (g : I → K) (hg : ∀ p i, v p (g i) ≤ u p) : tuple g ≤ Y := by
  obtain ⟨s,_,_,hs⟩ := cover (affine g) 0 0
  have h : affine g none = 1 := rfl
  rw [tuple,← tupleHeight h hs]
  apply le_trans _ (hu.mass s)
  refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
    (Real.log_le_log (zero_lt_one.trans_le (one_le_localMax h _)) ?_) (weight_nonneg p)
  apply ciSup_le
  rintro (_|i)
  · rw [h,map_one]
    exact hu.one p
  exact hg p i

variable {E : IntermediateField ℚ AA} [Algebra E K] {l : ℝ} {n : ℕ}

/-- Coefficients of the local monic plane equation. Its leading term
y^n is represented by the extra constant 1 in the affine tuple. -/
def localPlane (p : Fin n → Polynomial E) (x : Option K) (j : Fin n) : Polynomial K :=
  let f := (p j).map (algebraMap E K)
  x.elim (reflect (n-j.val) f) (fun α => taylor α f)

def localPlaneHeight (p : Fin n → Polynomial E) (x : Option K) : ℝ :=
  tuple (fun i : Fin n × Fin (B+1) => (localPlane p x i.1).coeff i.2.val)

private theorem translateCost (hl : 1 ≤ l) :
    ((B:ℝ)+1) + ((B+(B:ℝ)^2*l) + B*((B:ℝ)^5*l)) ≤ (B:ℝ)^7*l := by
  have h : ((B:ℝ)+1) + ((B+(B:ℝ)^2) + B*(B:ℝ)^5) ≤ (B:ℝ)^7 :=
    by exact_mod_cast (by decide +kernel : (B+1)+((B+B^2)+B*B^5) ≤ B^7)
  apply le_trans _ (mul_le_mul_of_nonneg_right h (zero_le_one.trans hl))
  linarith only [le_mul_of_one_le_right (show 0 ≤ (B:ℝ)+1+B by positivity) hl]

theorem localPlaneBound (p : Fin n → Polynomial E) (hl : 1 ≤ l)
    (hp : ∀ j, Controlled (p j) 1 B ((B:ℝ)^2*l)) {x : Option K}
    (hx : ∀ α, x = some α → absoluteLogHeight α ≤ (B:ℝ)^5*l) :
    localPlaneHeight p x ≤ (B:ℝ)^7*l := by
  have hv (j : Fin n) (i : ℕ) (q : Place K) :
      v q (((p j).map (algebraMap E K)).coeff i) ≤ archOnly K ((B:ℝ)^2*l) q := by
    rw [coeff_map]
    apply houseLocal
    have h := (hp j).2 i
    rw [coeff_map] at h
    exact h
  have ht := effectiveArch (K := K) (show 0 ≤ (B:ℝ)^2*l by positivity)
  cases x with
  | none =>
    have hy : (B:ℝ)^2*l ≤ (B:ℝ)^7*l :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by decide +kernel : B^2 ≤ B^7))
        (zero_le_one.trans hl)
    apply (ht.mono hy).tuple_le
    intro q i
    simp only [localPlane,Option.elim_none,coeff_reflect]
    exact hv _ _ _
  | some α =>
    have hα := effectiveScalar α (hx α rfl)
    have hc := (effectiveConv B).mul (((effectiveArch (K := K)
      (Nat.cast_nonneg B)).mul ht).mul (hα.pow B))
    apply (hc.mono (translateCost hl)).tuple_le
    intro q i
    exact taylorLocal q _ (natDegree_map_le.trans (hp i.1).1) (fun j => hv i.1 j q) α _

#print axioms localPlaneBound
end Buchi.S4.Window.NF.RR
