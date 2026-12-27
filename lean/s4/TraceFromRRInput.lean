import TraceFromRRLocalPlane
import TraceFromRRBranches

open Module Polynomial NumberField MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} {K I : Type} [Field K] [NumberField K] [Algebra E K]
  {m n : ℕ} {l : ℝ} {A : ℤ}

def localDegree (p : Fin n → Polynomial E) (x : Option K) : ℕ :=
  Finset.univ.sup fun i => (localPlane p x i).natDegree

omit [NumberField K] in
theorem localDegree_le (p : Fin n → Polynomial E) (x : Option K)
    (hp : ∀ j, (p j).natDegree ≤ n-j.val) : localDegree p x ≤ n := by
  apply Finset.sup_le
  intro j _
  have h : ((p j).map (algebraMap E K)).natDegree ≤ n-j.val :=
    natDegree_map_le.trans (hp j)
  apply le_trans _ (Nat.sub_le n j.val)
  cases x with
  | none => exact natDegree_reflect_le.trans (max_le le_rfl h)
  | some α =>
    simp only [localPlane,Option.elim_some,natDegree_taylor]
    exact h

/-- External Puiseux estimates, formulated at the *actual* coefficient
height and bidegree of the local monic equation. No desired B-power
bound on this height or on the vanishing matrix entries is a hypothesis. -/
def Row.Puiseux (r : Row K) (p : Fin n → Polynomial E) : Prop :=
  let P := localPlaneHeight p r.origin
  let d := localDegree p r.origin
  ∃ (κ : ℕ) (u w : Place K → ℝ), Effective u (P + Real.log 3) ∧
    Effective w ((3*(n:ℝ)-1)*P + 3*n*Real.log ((d:ℝ)*n) + 7*r.e*n) ∧
    (∀ t < κ, PowerSeries.coeff t r.ordinate = 0) ∧
    ∀ a t, κ ≤ t → t ≤ r.order → v a (PowerSeries.coeff t r.ordinate) ≤
      u a * w a ^ ((t:ℝ)/r.e - ((κ / r.e : ℕ) : ℝ))

theorem rowFromPlane (q : Fin n → Polynomial ℤ) (r : Row K)
    (hn' : 0 < n) (hn : n ≤ B) (hl : 1 ≤ l)
    (hq : ∀ i, (q i).natDegree ≤ n-i.val)
    (hA : |(A:ℝ)| ≤ Real.exp l) (hc : ∀ i t, |((q i).coeff t:ℝ)| ≤ Real.exp l)
    (hd : (planeGram (scaledOver E A q)).det ≠ 0)
    (hα : ∀ z, r.origin = some z → Polynomial.aeval z (planeGram (scaledOver E A q)).det = 0)
    (he : 0 < r.e) (he' : r.e ≤ B) (hk : r.order ≤ 6*B^3)
    (hpu : r.Puiseux (scaledOver E A q)) : r.Bounded l := by
  have hx := fun z hz => discriminantHeight q hn hl hq hA hc hd (hα z hz)
  have hp := localPlaneBound _ hl (scaledControl E q hn hl hq hA hc) hx
  have hdeg (i) : (scaledOver E A q i).natDegree ≤ n-i.val := by
    rw [← natDegree_map_eq_of_injective E.val.toRingHom.injective,scaledOver_map]
    exact scaledDegrees q hq i
  have ht := (localDegree_le _ r.origin hdeg).trans hn
  obtain ⟨κ,u,w,hu,hw,hinit,hjet⟩ := hpu
  exact r.bounded_of_puiseux κ hl hn' hn ht he he' hk hp hx u w hu hw hinit hjet

/-- The first allowed coefficient after clearing the discriminant.
The allowance is nonzero only at a distinguished point at infinity. -/
def Row.threshold (r : Row K) (m n allowance : ℕ) (Δ : Polynomial E) : ℕ :=
  r.origin.elim (r.e*(m+n-Δ.natDegree)-allowance)
    (fun α => r.e * rootMultiplicity α (Δ.map (algebraMap E K)))

omit [NumberField K] in
theorem Row.threshold_le (r : Row K) (a : ℕ) (Δ : Polynomial E) (hd : Δ ≠ 0)
    (he : r.e ≤ B) (hm : m = 4*B^2+8) (hn : n ≤ B) (hg : Δ.natDegree ≤ 2*B^2) :
    r.threshold m n a Δ ≤ 6*B^3 := by
  unfold Row.threshold
  cases r.origin with
  | none => exact infinity_order he hm hn
  | some α =>
    have hne : Δ.map (algebraMap E K) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap E K).injective).mpr hd
    have ht := natDegree_le_of_dvd (pow_rootMultiplicity_dvd _ α) hne
    rw [natDegree_pow,natDegree_X_sub_C,mul_one] at ht
    exact finite_order he (ht.trans (natDegree_map_le.trans hg))

#print axioms rowFromPlane
#print axioms Row.threshold_le
end Buchi.S4.Window.NF.RR
