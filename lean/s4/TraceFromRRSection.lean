import SpecializeTracePlane

open Module Polynomial MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} {n : ℕ}
  {F : Type} [Field F] [Algebra AA F]

/-- Division is performed only in the generic function field, never after
evaluation at a physical point. -/
def sectionValue (A : ℤ) (q : Fin n → Polynomial ℤ) (a x : F)
    (N : Fin n → Polynomial E) : F :=
  (∑ i : Fin n, Polynomial.aeval a ((N i).map E.val.toRingHom) * ((A:F)*x)^i.val) /
    Polynomial.aeval a ((planeGram (scaledOver E A q)).det.map E.val.toRingHom)

variable {K : Type} [Field K] [Algebra (Polynomial AA) K]
  [Algebra (Polynomial AA) F] [Algebra K F] [IsScalarTower (Polynomial AA) K F]
  [Algebra.IsSeparable K F] {A : ℤ} {a x : F}

theorem gramEvalNe (q : Fin n → Polynomial ℤ) (hn : 0 < n)
    (v : Basis (Fin n) K F) (hv : ∀ i, v i = ((A:F)*x)^i.val)
    (hev : ∀ p, algebraMap (Polynomial AA) F p = Polynomial.aeval a p)
    (hy : (A:F)*x^n + ∑ i : Fin n, Polynomial.aeval a (q i) * x^i.val = 0) :
    Polynomial.aeval a ((planeGram (scaledOver E A q)).det.map E.val.toRingHom) ≠ 0 := by
  let φ := toBase E K
  have hφ (z : Polynomial E) : algebraMap K F (φ z) =
      Polynomial.aeval a (z.map E.val.toRingHom) := by
    rw [← hev,IsScalarTower.algebraMap_apply (Polynomial AA) K F]
    rfl
  have ha := planeAction (scaledOver E A q) φ ((A:F)*x) v hv (by
    simp_rw [hφ,scaledOver_map]
    exact scaledRelation q hn hy)
  have hg := gramAction (scaledOver E A q) φ _ v hv ha
  have : Module.Finite K F := Module.Finite.of_basis v
  have hd := Algebra.discr_not_zero_of_basis K v
  rw [Algebra.discr_def,← hg,← RingHom.map_det] at hd
  rw [← hφ]
  exact (_root_.map_ne_zero _).mpr hd

theorem sectionSpec (q : Fin n → Polynomial ℤ) (N : Fin n → Polynomial E) (hn : 0 < n)
    (v : Basis (Fin n) K F) (hv : ∀ i, v i = ((A:F)*x)^i.val)
    (hev : ∀ p, algebraMap (Polynomial AA) F p = Polynomial.aeval a p)
    (hy : (A:F)*x^n + ∑ i : Fin n, Polynomial.aeval a (q i) * x^i.val = 0) :
    Polynomial.aeval a ((planeGram (scaledOver E A q)).det.map E.val.toRingHom) *
        sectionValue A q a x N =
      ∑ i : Fin n, Polynomial.aeval a ((N i).map E.val.toRingHom) * ((A:F)*x)^i.val := by
  unfold sectionValue
  exact mul_div_cancel₀ _ (gramEvalNe (E := E) q hn v hv hev hy)

#print axioms sectionSpec
end Buchi.S4.Window.NF.RR
