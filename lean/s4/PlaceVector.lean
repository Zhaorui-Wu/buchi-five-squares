import PlaceTransport
import PlaceTuple
import PrimitiveBudget
open NumberField Module MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF
variable {E A : Type} [Field E] [CharZero E] {n : ℕ}

/-- The whole finite array lies in a single number field. Only the
joint height of each row is bounded, normalized by that field degree. -/
def CommonVectorHeights (w : A → Fin (n^2+1) → E) (Y : ℝ) : Prop :=
  ∃ (K : IntermediateField ℚ E) (_ : NumberField K) (W : A → Fin (n^2+1) → K),
    (∀ r j, (W r j : E) = w r j) ∧ ∀ j,
      Height.logHeight (fun i : Option A => i.elim 1 (fun r => W r j)) / finrank ℚ K ≤ Y

def CommonHeights (w : Fin (n^2+1) → E) (Y : ℝ) : Prop :=
  ∃ (K : IntermediateField ℚ E) (_ : NumberField K) (W : Fin (n^2+1) → K),
    (∀ j, (W j : E) = w j) ∧ ∀ j, absoluteLogHeight (W j) ≤ Y

variable [IsAlgClosed E] [Algebra.IsAlgebraic ℚ E]

theorem common {w : Fin (n^2+1) → E} {Y : ℝ} (h : CommonHeights w Y) : RawBudget w Y := by
  classical
  obtain ⟨K,hK,W,hw,hy⟩ := h
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  obtain ⟨s₀,_,_,hs₀⟩ := cover W 0 0
  intro d hd b hb
  obtain ⟨s,hs,ι,t,V,a,u,ha,hu,hn,hw',hd',hb',hv,avg⟩ := transport s₀ d hd b hb
  refine ⟨ι,t,V,a,arch ∘ u,ha,hu,hn,hw',hd',hb',fun j => ?_⟩
  have eq (i : ι) : V i (w j) = v (u i) (W j) := by
    rw [← hw j]
    exact hv i (W j)
  simp_rw [eq]
  exact (avg (fun p => Real.log (max 1 (v p (W j))))).trans_le
    ((height _ (fun _ h => hs (hs₀ j h))).trans_le (hy j))

theorem synchronized [Fintype A] {w : A → Fin (n^2+1) → E} {Y : ℝ}
    (h : CommonVectorHeights w Y) : SynchronizedRaw w Y := by
  classical
  obtain ⟨K,hK,W,hw,hy⟩ := h
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let X (j : Fin (n^2+1)) (i : Option A) : K := i.elim 1 (fun r => W r j)
  obtain ⟨s₀,_,_,hs₀⟩ := cover (Function.uncurry X) 0 0
  intro d hd b hb
  obtain ⟨s,hs,ι,t,V,a,u,ha,hu,hn,hw',hd',hb',hv,avg⟩ := transport s₀ d hd b hb
  refine ⟨ι,t,V,a,arch ∘ u,ha,hu,hn,hw',hd',hb',fun j => ?_⟩
  have hx : X j none = 1 := rfl
  refine ⟨fun i => localMax (X j) (v (u i)), fun i _ => one_le_localMax hx _, ?_, ?_⟩
  · intro i _ r
    rw [← hw r j]
    exact (hv i (W r j)).trans_le (le_localMax (X j) (v (u i)) (some r))
  · exact (avg (fun p => Real.log (localMax (X j) (v p)))).trans_le
      ((tupleHeight hx (fun i _ h => hs (hs₀ (j,i) h))).trans_le (hy j))

#print axioms common
#print axioms synchronized
end Buchi.S4.Window.NF
