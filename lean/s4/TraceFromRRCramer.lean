import TraceFromRRDet
import SamplingMinors

open Matrix MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K I J T : Type} [Field K] [NumberField K] [Fintype I] [Fintype J] {H : ℝ}

/-- No cost proportional to the number of constraint rows: select a
nonsingular subsystem before bounding the two Cramer determinants. -/
theorem solutionHeight (A : Matrix I J K) (hA : ∀ i j, absoluteLogHeight (A i j) ≤ H)
    (hin : Function.Injective A.mulVec) (x : J → K)
    (hb : ∀ i, absoluteLogHeight (A.mulVec x i) ≤ H) (j : J) :
    absoluteLogHeight (x j) ≤ 2 * ((Fintype.card J : ℝ)^2 * (1 + H)) := by
  classical
  obtain ⟨r,hr⟩ := chooseMinor A hin
  let D := A.submatrix r id
  have hd : D.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det D).mp hr)
  let b := D.mulVec x
  have he : D.det • x = D.cramer b := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hr)
    change D.mulVec _ = D.mulVec _
    rw [mulVec_smul, mulVec_cramer]
  have h := congrFun he j
  rw [Pi.smul_apply, smul_eq_mul, cramer_apply] at h
  have hD (i t) : absoluteLogHeight (D i t) ≤ H := hA (r i) t
  have hN (i t) : absoluteLogHeight (D.updateCol j b i t) ≤ H := by
    by_cases ht : t = j
    · subst t
      have ht' : absoluteLogHeight (b i) ≤ H := hb (r i)
      simpa using ht'
    simpa [ht] using hD i t
  have ht := Height.logHeight₁_mul_le (D.updateCol j b).det D.det⁻¹
  rw [Height.logHeight₁_inv,← h,mul_right_comm,mul_inv_cancel₀ hd,one_mul,h] at ht
  rw [two_mul]
  refine le_trans ?_ (add_le_add (detHeight _ hN) (detHeight _ hD))
  unfold absoluteLogHeight
  rw [← add_div]
  exact div_le_div_of_nonneg_right ht (by positivity)

theorem bitHeight (hH : 0 ≤ H) {x : K} (h : x = 0 ∨ x = 1) :
    absoluteLogHeight x ≤ H := by
  rcases h with rfl|rfl <;> simpa [absoluteLogHeight] using hH

/-- A vector in the kernel determined by zero/one values at selected
coordinates has small height. The selected coordinates need not be all free. -/
theorem normalizedHeight [Fintype T] (A : Matrix I J K) (hH : 0 ≤ H)
    (hA : ∀ i j, absoluteLogHeight (A i j) ≤ H) (r : T → J)
    (hin : ∀ y, A.mulVec y = 0 → (∀ t, y (r t) = 0) → y = 0)
    (x : J → K) (hx : A.mulVec x = 0) (hb : ∀ t, x (r t) = 0 ∨ x (r t) = 1)
    (j : J) : absoluteLogHeight (x j) ≤ 2 * ((Fintype.card J : ℝ)^2 * (1 + H)) := by
  classical
  let M : Matrix (I ⊕ T) J K := Matrix.of (Sum.elim A (fun t => Pi.single (r t) 1))
  have he (y : J → K) (t : T) : M.mulVec y (.inr t) = y (r t) :=
    single_one_dotProduct _ _
  apply solutionHeight M _ _ x _ j
  · rintro (i|t) l
    · exact hA i l
    apply bitHeight hH
    change (Pi.single (r t) (1:K) : J → K) l = 0 ∨ (Pi.single (r t) (1:K) : J → K) l = 1
    by_cases h : l = r t <;> simp [h]
  · intro y z hy
    have hh : M.mulVec (y-z) = 0 := by rw [mulVec_sub,hy,sub_self]
    apply sub_eq_zero.mp
    refine hin _ (funext fun i => congrFun hh (.inl i)) ?_
    intro t
    rw [← he (y-z) t,hh,Pi.zero_apply]
  · rintro (i|t)
    · apply bitHeight hH
      exact Or.inl (congrFun hx i)
    rw [he]
    exact bitHeight hH (hb t)

#print axioms normalizedHeight
end Buchi.S4.Window.NF.RR
