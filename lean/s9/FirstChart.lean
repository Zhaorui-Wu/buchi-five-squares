import FirstPoint
import ExtendKernel

open MvPolynomial
open scoped Polynomial
namespace Buchi.S9
noncomputable section

variable {k E D K L : Type} [Field k] [Field E] [Field D] [Field K] [Field L]
    [Algebra E D] [Algebra k K] [Algebra D L] [Algebra k L]
    (p : ℕ) (r : (Slots k 21)[X] →+* E) (t : D) (ι : K →ₐ[k] L)

/-- Extend the first cone chart to the coefficient field of the combinations,
    retaining the positive coordinates of the second vector as variables. -/
def firstChartMap : BoxSlots K 21 →+* MvPolynomial (Fin 21) L :=
  eval₂Hom (C.comp ι.toRingHom) (fun i => MvPolynomial.map (algebraMap D L)
    (firstPoint p r t (X i)))

@[simp] theorem firstChartMap_C (a : K) :
    firstChartMap p r t ι (C a) = C (ι a) := by
  simp [firstChartMap]

@[simp] theorem firstChartMap_z :
    firstChartMap p r t ι (X none) = C (algebraMap D L t) := by
  simp [firstChartMap, firstPoint]

@[simp] theorem firstChartMap_first (i : Fin 22) :
    firstChartMap p r t ι (X (some (false,i))) = C (algebraMap D L
      (t^(p^i.val) * algebraMap E D (r (Polynomial.C (coords k 21 i.val))))) := by
  simp [firstChartMap, firstPoint]

@[simp] theorem firstChartMap_y :
    firstChartMap p r t ι (X (some (true,0))) =
      C (algebraMap D L (t * algebraMap E D (r Polynomial.X))) := by
  simp [firstChartMap, firstPoint]

@[simp] theorem firstChartMap_slot (i : Fin 21) :
    firstChartMap p r t ι (X (some (true,i.succ))) = X i := by
  simp [firstChartMap, firstPoint]

variable [Algebra k E] [Algebra k D] [IsScalarTower k E D] [IsScalarTower k D L]

private theorem firstPoint_C (hr : r.comp (firstGround k) = algebraMap k E) (a : k) :
    firstPoint p r t (C a) = C (algebraMap k D a) := by
  have ha : r (firstGround k a) = algebraMap k E a := DFunLike.congr_fun hr a
  simp [firstPoint, ha, IsScalarTower.algebraMap_apply k E D]

theorem firstChartMap_map (hr : r.comp (firstGround k) = algebraMap k E) (g : BoxSlots k 21) :
    firstChartMap p r t ι (MvPolynomial.map (algebraMap k K) g) =
      MvPolynomial.map (algebraMap D L) (firstPoint p r t g) :=
  extend_chart_map _ (firstPoint_C p r t hr) ι g

theorem first_chart {F : k[X][X]} {H : BoxSlots k 21} {d : ℕ}
    (hr : r.comp (firstGround k) = algebraMap k E)
    (hker : ∀ a, r a = 0 ↔ F.map C ∣ a)
    (htt : Transcendental E t) (hp : Prime H)
    (hd : IsWeightedHomogeneous (hWeight p) H d)
    (hF : flattenPair k 21 H = C (F.map C)) (hz : ¬ X none ∣ H)
    (hlin : ∀ {I : Type} (b : I → K), LinearIndependent k b →
      LinearIndependent D (fun i => ι (b i))) :
    Reduction.System.Chart (MvPolynomial.map (algebraMap k K) H) (retained 21)
      (firstChartMap p r t ι) := by
  have h := firstPoint_ker p r t hker htt H d hp hd hF hz
  refine ⟨extend_kernel _ H h (firstPoint_C p r t hr) ι hlin,?_,?_,?_⟩
  · intro a
    simp
  · rintro (_|⟨b,j⟩) hj
    · simp
    cases b
    · simp
    · cases j using Fin.cases <;> simp [retained] at hj ⊢
  · rintro (_|⟨b,j⟩) hj
    · simp [retained] at hj
    cases b
    · simp [retained] at hj
    · cases j using Fin.cases <;> simp [retained] at hj ⊢

#print axioms first_chart
#print axioms firstChartMap_map
end
end Buchi.S9
