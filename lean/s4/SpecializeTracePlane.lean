import SpecializeTraceMark
import SpecializePlane
open Polynomial Module
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers
variable {n : ℕ} {A : ℤ} {l : ℝ}

def scaledOver (E : IntermediateField ℚ AA) (A : ℤ) (q : Fin n → Polynomial ℤ)
    (i : Fin n) : Polynomial E :=
  Polynomial.C ((A:E)^(n-i.val-1)) * (q i).map (algebraMap ℤ E)

theorem scaledOver_map (E : IntermediateField ℚ AA) (q : Fin n → Polynomial ℤ) (i : Fin n) :
    (scaledOver E A q i).map E.val.toRingHom = scaledPlane A q i := by
  rw [scaledOver,scaledPlane,Polynomial.map_mul,Polynomial.map_C,map_pow,map_intCast,
    Polynomial.map_map,show E.val.toRingHom.comp (algebraMap ℤ E) = algebraMap ℤ AA from
      Subsingleton.elim _ _]

theorem scaledControl (E : IntermediateField ℚ AA) (q : Fin n → Polynomial ℤ)
    (hn : n ≤ B) (hl : 1 ≤ l) (hq : ∀ i, (q i).natDegree ≤ n-i.val)
    (hA : |(A:ℝ)| ≤ Real.exp l) (hc : ∀ i t, |((q i).coeff t:ℝ)| ≤ Real.exp l)
    (i : Fin n) : Controlled (scaledOver E A q i) 1 B ((B:ℝ)^2*l) := by
  refine ⟨?_,fun t => ?_⟩
  · rw [← natDegree_map_eq_of_injective E.val.toRingHom.injective,scaledOver_map]
    exact (scaledDegrees q hq i).trans ((Nat.sub_le _ _).trans hn)
  rw [scaledOver_map,scaledPlane,coeff_C_mul,coeff_map]
  change House ((A:AA)^(n-i.val-1) * ((q i).coeff t:AA)) 1 _
  refine ⟨Nat.one_pos,?_,?_,?_⟩
  · rw [Nat.cast_one]
    exact Real.one_le_exp_iff.mpr (by positivity)
  · rw [Nat.cast_one,one_mul]
    exact ((isIntegral_intCast A).pow _).mul (isIntegral_intCast _)
  intro σ
  rw [map_mul,map_pow,map_intCast,map_intCast,norm_mul,norm_pow,
    Complex.norm_intCast,Complex.norm_intCast]
  apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hA _) (hc i t)
    (abs_nonneg _) (by positivity)).trans
  rw [← pow_succ,← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hl)
  exact_mod_cast (show n-i.val-1+1 ≤ n by omega).trans
    (hn.trans (by decide +kernel : B ≤ B^2))

variable {E : IntermediateField ℚ AA} [NumberField E] {K F : Type} [Field K]
  [Algebra (Polynomial AA) K] [IsFractionRing (Polynomial AA) K]
  [Field F] [Algebra AA F] [Algebra (Polynomial AA) F] [Algebra K F]
  [IsScalarTower (Polynomial AA) K F]

/-- The integer plane input of §4.1 and the numerator data of §4.2
suffice for the quantitative marked norm used in §4.3. -/
theorem markedNormOfPlane [Algebra.IsSeparable K F] {a x f : F} {u b : AA} {D : Mark AA F}
    (ha : Small D.a (24*B) ((B:ℝ)^70*l))
    (hx : D.x = algebraMap AA F u * f + algebraMap AA F b)
    (hu : Small u (24*B) ((B:ℝ)^70*l)) (hb : Small b (24*B) ((B:ℝ)^70*l))
    (q : Fin n → Polynomial ℤ) (N : Fin n → Polynomial E)
    (hE : finrank ℚ E ≤ 24*B) (hn : n ≤ B) (hn' : 0 < n) (hl : 1 ≤ l)
    (hq : ∀ i, (q i).natDegree ≤ n-i.val)
    (hA : |(A:ℝ)| ≤ Real.exp l) (hc : ∀ i t, |((q i).coeff t:ℝ)| ≤ Real.exp l)
    (hN : NumeratorData N l) (v : Basis (Fin n) K F) (hv : ∀ i, v i = ((A:F)*x)^i.val)
    (hev : ∀ p, algebraMap (Polynomial AA) F p = Polynomial.aeval a p)
    (hf : IsIntegral (Polynomial AA) f)
    (hy : (A:F)*x^n + ∑ i : Fin n, Polynomial.aeval a (q i) * x^i.val = 0)
    (he : Polynomial.aeval a ((planeGram (scaledOver E A q)).det.map E.val.toRingHom) * f =
      ∑ i : Fin n, Polynomial.aeval a ((N i).map E.val.toRingHom) * ((A:F)*x)^i.val) :
    MarkedNorm a D l := by
  refine markedNormOfPower ha hx hu hb (scaledOver E A q) N hE hn hl
    (scaledControl E q hn hl hq hA hc) hN v hv hev hf ?_ he
  simp_rw [scaledOver_map]
  exact scaledRelation q hn' hy

#print axioms markedNormOfPlane
end Buchi.S4.Window.NF
