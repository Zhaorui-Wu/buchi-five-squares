import TraceFromRRBudget

open NumberField MordellPlaneCurves.AbcStatement
open PowerSeries (coeff)
noncomputable section
namespace Buchi.S4.Window.NF.RR

/-- One vanishing condition above a finite point (some α), or above
infinity (none). At infinity ordinate is the series for y/ξ. -/
structure Row (K : Type) [Field K] where
  origin : Option K
  e : ℕ
  order : ℕ
  ordinate : PowerSeries K

variable {K I : Type} [Field K] {m n : ℕ} {l : ℝ}

def Row.abscissa (r : Row K) : PowerSeries K :=
  r.origin.elim 1 fun α => PowerSeries.C α + PowerSeries.X^r.e

def Row.shift (r : Row K) (m n i j : ℕ) : ℕ :=
  r.origin.elim (r.e * (m+n-i-j)) (fun _ => 0)

def Row.term (r : Row K) (c : Fin n × Fin (m+1)) : PowerSeries K :=
  PowerSeries.X ^ (r.shift m n c.2 c.1) * (r.abscissa ^ c.2.val * r.ordinate ^ c.1.val)

def system (n m : ℕ) (r : I → Row K) : Matrix I (Fin n × Fin (m+1)) K :=
  Matrix.of fun i c => coeff (r i).order ((r i).term c)

theorem system_ker (r : I → Row K) (x : Fin n × Fin (m+1) → K) :
    (system n m r).mulVec x = 0 ↔ ∀ i,
      coeff (r i).order (∑ c, PowerSeries.C (x c) * (r i).term c) = 0 := by
  simp only [funext_iff,Matrix.mulVec,dotProduct,system,Matrix.of_apply,Pi.zero_apply,
    map_sum,PowerSeries.coeff_C_mul]
  simp only [mul_comm]

variable [NumberField K]

/-- Input from the finite discriminant roots and the two Puiseux
majorants. The majorants need not be shared between different branches. -/
def Row.Bounded (r : Row K) (l : ℝ) : Prop :=
  0 < r.e ∧ r.order ≤ 6*B^3 ∧
  (∀ α, r.origin = some α → absoluteLogHeight α ≤ (B:ℝ)^5*l) ∧
  ∃ u w : Place K → ℝ, Effective u ((B:ℝ)^9*l) ∧ Effective w ((B:ℝ)^9*l) ∧
    ∀ p t, t ≤ r.order → v p (coeff t r.ordinate) ≤ u p * w p ^ t

theorem system_height (r : I → Row K) (hn : n ≤ B) (hm : m = 4*B^2+8)
    (hl : 1 ≤ l) (hr : ∀ i, (r i).Bounded l) :
    ∀ i c, absoluteLogHeight (system n m r i c) ≤ (B:ℝ)^14*l := by
  intro i c
  obtain ⟨he,hk,hα,u,w,hu,hw,hy⟩ := hr i
  have hz : Jet (r i).abscissa (r i).order ((B:ℝ)^5*l) := by
    unfold Row.abscissa
    cases h : (r i).origin with
    | none => exact Jet.one (by positivity)
    | some x => exact Jet.coordinate x he (hα x h)
  exact jetEntry hl hk ((Nat.le_of_lt_succ c.2.isLt).trans hm.le)
    (c.1.isLt.le.trans hn) hz (Jet.of_geometric hu hw hy) _ _ le_rfl

#print axioms system_ker
#print axioms system_height
end Buchi.S4.Window.NF.RR
