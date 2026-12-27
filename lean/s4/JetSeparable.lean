import JetCompanion
import JetEquationDef

open Polynomial MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4.Window.NF.RR.JD
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {K : Type} [Field K] {E : IntermediateField ℚ AA} [Algebra E K] {n : ℕ}

private theorem reflected (q : K[X]) {N e : ℕ} (hq : q.natDegree ≤ N) :
    let f := algebraMap K[X] (FractionRing K[X])
    let r := f (X^e)
    f (expand K e (reflect N q)) = aeval r⁻¹ q * r^N := by
  intro f r
  have hr : r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (pow_ne_zero _ X_ne_zero)
  let : Invertible (r⁻¹) := invertibleOfNonzero (inv_ne_zero hr)
  have h := eval₂_reflect_mul_pow (algebraMap K (FractionRing K[X])) r⁻¹ N q hq
  rw [invOf_eq_inv,inv_inv,← aeval_def,← aeval_def] at h
  rw [← h, mul_assoc, ← mul_pow, inv_mul_cancel₀ hr, one_pow, mul_one]
  rw [show r = algebraMap K[X] (FractionRing K[X]) (X^e) from rfl,
    aeval_algebraMap_apply,expand_eq_comp_X_pow,comp_eq_aeval]

private theorem local_change (p : Fin n → Polynomial E) (b : Row K)
    (hd : ∀ i, (p i).natDegree ≤ n-i.val) (he : 0 < b.e) :
    ∃ (φ : E[X] →+* FractionRing K[X]) (r : FractionRing K[X]),
      Function.Injective φ ∧ r ≠ 0 ∧
      ∀ i, algebraMap K[X] (FractionRing K[X]) (expand K b.e (localPlane p b.origin i)) =
        φ (p i) * r^(n-i.val) := by
  let f := algebraMap K[X] (FractionRing K[X])
  let g := mapRingHom (algebraMap E K)
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hg : Function.Injective g := Polynomial.map_injective _ (algebraMap E K).injective
  cases ho : b.origin with
  | some α =>
    refine ⟨f.comp ((expand K b.e).toRingHom.comp ((taylorAlgHom α).toRingHom.comp g)),1,
      hf.comp ((expand_injective he).comp ((taylor_injective α).comp hg)),one_ne_zero,?_⟩
    intro i
    rw [one_pow, mul_one]
    rfl
  | none =>
    let r := f (X^b.e)
    have ht : Transcendental K r :=
      (transcendental_algebraMap_iff hf).mpr ((transcendental_X K).pow he)
    have hi : Transcendental K r⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
    refine ⟨(aeval r⁻¹).toRingHom.comp g, r, (transcendental_iff_injective.mp hi).comp hg,
      (map_ne_zero_iff f hf).mpr (pow_ne_zero _ X_ne_zero),?_⟩
    intro i
    exact reflected ((p i).map (algebraMap E K)) (natDegree_map_le.trans (hd i))

/-- A local shift or inversion, followed by the ramified parameter change,
preserves separability of the monic equation over the rational function field. -/
theorem equation_separable (p : Fin n → Polynomial E) (b : Row K) (_hn : 0 < n)
    (hd : ∀ i, (p i).natDegree ≤ n-i.val) (hδ : (planeGram p).det ≠ 0) (he : 0 < b.e) :
    ((equation p b).map (algebraMap K[X] (FractionRing K[X]))).Separable := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  obtain ⟨φ,r,hφ,hr,h⟩ := local_change p b hd he
  simp only [equation,Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_sum,
    Polynomial.map_mul,map_C,h]
  exact separable_scaled p φ hφ hδ r hr

#print axioms equation_separable
end
end Buchi.S4.Window.NF.RR.JD
