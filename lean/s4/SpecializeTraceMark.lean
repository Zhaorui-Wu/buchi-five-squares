import SpecializeTraceNumerator
open Polynomial NumberField Module MordellPlaneCurves.AbcStatement
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers

variable {E : IntermediateField ℚ AA} [NumberField E] {n : ℕ} {l : ℝ}
  {K F : Type} [Field K] [Algebra (Polynomial AA) K] [IsFractionRing (Polynomial AA) K]
  [Field F] [Algebra AA F] [Algebra (Polynomial AA) F] [Algebra K F]
  [IsScalarTower (Polynomial AA) K F]

/-- From a power basis and the §4 numerator N, construct the discriminant
and multiplication matrix. The latter is N evaluated on the companion
matrix. No entries of either trace pairing, estimates on the discriminant,
or height assumptions on multiplication matrices are required. -/
theorem markedNormOfPower [Algebra.IsSeparable K F] {a y f : F} {u b : AA} {D : Mark AA F}
    (ha : Small D.a (24*B) ((B:ℝ)^70*l))
    (hx : D.x = algebraMap AA F u * f + algebraMap AA F b)
    (hu : Small u (24*B) ((B:ℝ)^70*l)) (hb : Small b (24*B) ((B:ℝ)^70*l))
    (p N : Fin n → Polynomial E)
    (hE : finrank ℚ E ≤ 24*B) (hn : n ≤ B) (hl : 1 ≤ l)
    (hp : ∀ i, Controlled (p i) 1 B ((B:ℝ)^2*l)) (hN : NumeratorData N l)
    (v : Basis (Fin n) K F) (hv : ∀ i, v i = y^i.val)
    (hev : ∀ p, algebraMap (Polynomial AA) F p = Polynomial.aeval a p)
    (hf : IsIntegral (Polynomial AA) f)
    (hy : y^n + ∑ i : Fin n, Polynomial.aeval a ((p i).map E.val.toRingHom) * y^i.val = 0)
    (he : Polynomial.aeval a ((planeGram p).det.map E.val.toRingHom) * f =
      ∑ i : Fin n, Polynomial.aeval a ((N i).map E.val.toRingHom) * y^i.val) :
    MarkedNorm a D l := by
  let φ := toBase E K
  have hφ (z : Polynomial E) : algebraMap K F (φ z) =
      Polynomial.aeval a (z.map E.val.toRingHom) := by
    rw [← hev,IsScalarTower.algebraMap_apply (Polynomial AA) K F]
    rfl
  have hA := planeAction p φ y v hv (by simpa only [hφ] using hy)
  have hG := gramAction p φ y v hv hA
  have : Module.Finite K F := Module.Finite.of_basis v
  have hne : (planeGram p).det ≠ 0 := by
    intro h
    have hd := Algebra.discr_not_zero_of_basis K v
    rw [Algebra.discr_def,← hG,← RingHom.map_det,h,map_zero] at hd
    exact hd rfl
  have hm := numeratorEntry p N hE hn hl hp hN
  refine markedNormOfDiscriminant ha hx hu hb (planeNumerator p N) hE hn hl
    (fun i j => (hm i j).1) (fun i j r _ => (hm i j).2 r)
    (planeGram p).det hne (gramLeading p hE hn hl hp) v hev hf ?_
  rw [he]
  have h := numeratorAction p N φ y v hA
  simp_rw [hφ] at h
  exact h

#print axioms markedNormOfPower
end Buchi.S4.Window.NF
