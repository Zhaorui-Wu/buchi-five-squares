import EntryRows
import ParamIntegerKernel

/-! Stronger numerical budget for the rational parameter. This version
needs only individual coefficient heights up to the indicated order. -/
open Module
open PowerSeries (coeff)
open MordellPlaneCurves.AbcStatement MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR.Sharp
variable {K I : Type} [Field K] [NumberField K] {n : ℕ} {l : ℝ}

def Bounded (r : Row K) (l : ℝ) : Prop :=
  0 < r.e ∧ r.order ≤ 6*B^3 ∧
  (∀ α, r.origin = some α → absoluteLogHeight α ≤ (B:ℝ)^5*l) ∧
  ∀ t, t ≤ r.order → absoluteLogHeight (PowerSeries.coeff t r.ordinate) ≤ 1000*(B:ℝ)^10*l

theorem below_bounded {r : I → Row K}
    (hr : ∀ i, Bounded (r i) l) : ∀ a, Bounded (below r a) l := by
  intro a
  obtain ⟨he,hk,hα,hy⟩ := hr a.1
  exact ⟨he,a.2.isLt.le.trans hk,hα,fun t ht => hy t (ht.trans a.2.isLt.le)⟩

theorem jetCost {k i j : ℕ} (hl : 1 ≤ l) (hk : k ≤ 6*B^3)
    (hi : i ≤ 4*B^2+8) (hj : j ≤ B) :
    (k:ℝ)+1 + ((i:ℝ)*(k+1+(B:ℝ)^5*l) +
      (j:ℝ)*(k+1+(k+1)*(1000*(B:ℝ)^10*l))) ≤ 100000*(B:ℝ)^14*l := by
  have h : (k:ℝ)+1 + ((i:ℝ)*(k+1+(B:ℝ)^5) +
      (j:ℝ)*(k+1+(k+1)*(1000*(B:ℝ)^10))) ≤ 100000*(B:ℝ)^14 := by
    have hw : k+1 + (i*(k+1+B^5) + j*(k+1+(k+1)*(1000*B^10))) ≤ 100000*B^14 := by
      apply le_trans _ (by decide +kernel :
        6*B^3+1 + ((4*B^2+8)*(6*B^3+1+B^5) +
          B*(6*B^3+1+(6*B^3+1)*(1000*B^10))) ≤ 100000*B^14)
      gcongr
    exact_mod_cast hw
  have hx : (k:ℝ)+1 ≤ (k+1 : ℝ)*l := le_mul_of_one_le_right (by positivity) hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (zero_le_one.trans hl))
  calc
    _ ≤ ((k:ℝ)+1)*l + ((i:ℝ)*((k+1)*l+(B:ℝ)^5*l) +
        (j:ℝ)*((k+1)*l+(k+1)*(1000*(B:ℝ)^10*l))) := by gcongr
    _ = _ := by ring

theorem system_majorant (b : I → Row K) (hn : n ≤ B) (hl : 1 ≤ l)
    (hb : ∀ i, Bounded (b i) l) (i : I) :
    ∃ u : Place K → ℝ, Effective u (100000*(B:ℝ)^14*l) ∧
      ∀ p j, v p (system n (4*B^2+8) b i j) ≤ u p := by
  obtain ⟨he,hk,hα,hy⟩ := hb i
  have hx : Jet (b i).abscissa (b i).order ((B:ℝ)^5*l) := by
    unfold Row.abscissa
    cases h : (b i).origin with
    | none => exact Jet.one (by positivity)
    | some x => exact Jet.coordinate x he (hα x h)
  obtain ⟨X,hX,hx⟩ := hx
  obtain ⟨Y,hY,hy⟩ := Jet.of_entries hy
  have c := effectiveConv (K := K) (b i).order
  have x := c.mul hX
  have y := c.mul hY
  have g := c.mul ((x.pow (4*B^2+8)).mul (y.pow B))
  refine ⟨_,⟨g.one,fun s => (g.mass s).trans (jetCost hl hk le_rfl le_rfl)⟩,?_⟩
  intro p j
  simp only [system,Matrix.of_apply,Row.term,PowerSeries.coeff_X_pow_mul']
  split
  · apply convBound p _ _ _ (Nat.sub_le _ _)
    · intro r hr
      exact (conv_pow (hx p) j.2.val r hr).trans
        (pow_le_pow_right₀ (x.one p) (Nat.le_of_lt_succ j.2.isLt))
    · intro r hr
      exact (conv_pow (hy p) j.1.val r hr).trans
        (pow_le_pow_right₀ (y.one p) (j.1.isLt.le.trans hn))
  · rw [map_zero]
    exact zero_le_one.trans (g.one p)

local notation "AA" => AlgebraicNumbers
local notation "Q₀" => (⊥ : IntermediateField ℚ AA)
variable [Fintype I] [Algebra Q₀ K] [IsGalois Q₀ K]

theorem integerKernel (b : I → Row K) (hn : n ≤ B) (hl : 1 ≤ l)
    (hc : Closed Q₀ b) (hb : ∀ i, Bounded (b i) l)
    (hd : n+1 ≤ finrank K (solutions (system n (4*B^2+8) (below b)))) :
    ∃ W : Fin (n+1) → Col n → ℤ, LinearIndependent ℚ (fun i j => (W i j : ℚ)) ∧
      (∀ i, (system n (4*B^2+8) (below b)).mulVec (fun j => (W i j : K)) = 0) ∧
      ∀ i j, |(W i j : ℝ)| ≤ Real.exp ((B:ℝ)^18*l) := by
  exact integerKernelOfMajorant b hn hl hc (system_majorant _ hn hl (below_bounded hb)) hd

#print axioms integerKernel
end Buchi.S4.Window.NF.RR.Sharp
