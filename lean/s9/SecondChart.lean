import ScaleKernel
import ExtendKernel

open MvPolynomial
open scoped Polynomial
namespace Buchi.S9
noncomputable section

variable {k E D K L : Type} [Field k] [Field E] [Field D] [Field K] [Field L]
    [Algebra k E] [Algebra E D] [Algebra k K] [Algebra D L] [Algebra k L]
    (p : ℕ) (x v : E) (t : D) (ι : K →ₐ[k] L)

/-- Change the coefficient field of the cone chart without specializing
    the positive slots. -/
def secondChartMap : SecondSlots K →+* MvPolynomial (Fin 21) L :=
  eval₂Hom (C.comp ι.toRingHom) (fun i => MvPolynomial.map (algebraMap D L)
    (scalePoint (k := k) p x v t (X i)))

@[simp] theorem secondChartMap_C (r : K) :
    secondChartMap p x v t ι (C r) = C (ι r) := by
  simp [secondChartMap]

@[simp] theorem secondChartMap_z :
    secondChartMap p x v t ι (X none) = C (algebraMap D L t) := by
  simp [secondChartMap,scalePoint]

@[simp] theorem secondChartMap_v :
    secondChartMap p x v t ι (X (some none)) =
      C (algebraMap D L (t^(p^21) * algebraMap E D v)) := by
  simp [secondChartMap,scalePoint]

@[simp] theorem secondChartMap_x :
    secondChartMap p x v t ι (X (some (some none))) =
      C (algebraMap D L (t * algebraMap E D x)) := by
  simp [secondChartMap,scalePoint]

@[simp] theorem secondChartMap_slot (i : Fin 21) :
    secondChartMap p x v t ι (X (some (some (some i)))) = X i := by
  simp [secondChartMap,scalePoint]

variable [Algebra k D] [IsScalarTower k E D] [IsScalarTower k D L]

private theorem scalePoint_C (r : k) :
    scalePoint p x v t (C r) = C (algebraMap k D r) := by
  simp [scalePoint,IsScalarTower.algebraMap_apply k E D]

theorem secondChartMap_map (g : SecondSlots k) :
    secondChartMap p x v t ι (MvPolynomial.map (algebraMap k K) g) =
      MvPolynomial.map (algebraMap D L) (scalePoint p x v t g) :=
  extend_chart_map _ (scalePoint_C p x v t) ι g

theorem second_chart {c : k[X][X]} {H : SecondSlots k} {d : ℕ}
    (hker : ∀ f : k[X][X], Polynomial.eval₂RingHom (Polynomial.aeval x).toRingHom v f = 0 ↔
      curveStar (p^21) c ∣ f)
    (htt : Transcendental E t) (hp : Prime H)
    (hd : IsWeightedHomogeneous (secondWeight p) H d)
    (hF : flattenSecond k H = (curveStar (p^21) c).map C)
    (hz : ¬ X none ∣ H)
    (hlin : ∀ {I : Type} (b : I → K), LinearIndependent k b →
      LinearIndependent D (fun i => ι (b i))) :
    Reduction.System.Chart (MvPolynomial.map (algebraMap k K) H) secondRetained
      (secondChartMap p x v t ι) := by
  have h := scalePoint_ker p c x v hker t htt H d hp hd hF hz
  refine ⟨extend_kernel _ H h (scalePoint_C p x v t) ι hlin,?_,?_,?_⟩
  · intro b
    simp
  · rintro (_|(_|(_|j))) hj <;> simp [secondRetained] at hj ⊢
  · rintro (_|(_|(_|j))) hj <;> simp [secondRetained] at hj ⊢

#print axioms second_chart
end
end Buchi.S9
