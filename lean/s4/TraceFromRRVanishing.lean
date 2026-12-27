import TraceFromRRExpand
import TraceFromRRPuiseux

open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
variable {K I : Type} [Field K] {m n : ℕ} {l : ℝ}

/-- Regard the order carried by each branch as the first *allowed*
coefficient. Impose all lower rows, including none for threshold zero. -/
def below (r : I → Row K) (a : Σ i, Fin (r i).order) : Row K :=
  { r a.1 with order := a.2.val }

theorem below_closed {E : Type} [Field E] [Algebra E K] {r : I → Row K}
    (hc : Closed E r) : Closed E (below r) := by
  intro σ a
  obtain ⟨j,h⟩ := hc σ a.1
  have he : (r a.1).order = (r j).order := by rw [h]; rfl
  refine ⟨⟨j,⟨a.2.val,a.2.isLt.trans_eq he⟩⟩,?_⟩
  simp only [below,h]
  rfl

theorem below_bounded [NumberField K] {r : I → Row K}
    (hr : ∀ i, (r i).Bounded l) : ∀ a, (below r a).Bounded l := by
  intro a
  obtain ⟨he,hk,hα,u,w,hu,hw,hy⟩ := hr a.1
  exact ⟨he,a.2.isLt.le.trans hk,hα,u,w,hu,hw,fun p t ht =>
    hy p t (ht.trans a.2.isLt.le)⟩

theorem below_kernel {E : IntermediateField ℚ AA} [Algebra E K]
    (r : I → Row K) (N : Fin n → Polynomial E) :
    (system n m (below r)).mulVec (coeffVector K m N) = 0 ↔
      ∀ i, PowerSeries.X ^ (r i).order ∣ (r i).expand m N := by
  rw [Row.kernel_iff]
  simp only [PowerSeries.X_pow_dvd_iff]
  exact ⟨fun h i t ht => h ⟨i,⟨t,ht⟩⟩,fun h a => h a.1 a.2.val a.2.isLt⟩

#print axioms below_closed
#print axioms below_bounded
#print axioms below_kernel
end Buchi.S4.Window.NF.RR
