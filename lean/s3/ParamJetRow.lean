import TraceFromRRRows

/-! A single majorant for the whole jet matrix row, not one per entry. -/
open PowerSeries (coeff)
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K I : Type} [Field K] [NumberField K] {n k : ℕ} {l : ℝ}

theorem conv_pow {z : PowerSeries K} {p : Place K} {u : ℝ}
    (hz : ∀ r ≤ k, v p (coeff r z) ≤ u) (i : ℕ) :
    ∀ r ≤ k, v p (coeff r (z^i)) ≤ (conv p k * u)^i := by
  induction i with
  | zero =>
    intro r _
    rw [pow_zero,pow_zero,PowerSeries.coeff_one]
    split <;> simp
  | succ i ih =>
    intro r hr
    rw [pow_succ,pow_succ]
    exact (convBound p ih hz r hr).trans_eq (by ring)

theorem system_majorant (b : I → Row K) (hn : n ≤ B) (hl : 1 ≤ l)
    (hb : ∀ i, (b i).Bounded l) (i : I) :
    ∃ u : Place K → ℝ, Effective u ((B:ℝ)^14*l) ∧
      ∀ p j, v p (system n (4*B^2+8) b i j) ≤ u p := by
  obtain ⟨he,hk,hα,u,w,hu,hw,hy⟩ := hb i
  have hx : Jet (b i).abscissa (b i).order ((B:ℝ)^5*l) := by
    unfold Row.abscissa
    cases h : (b i).origin with
    | none => exact Jet.one (by positivity)
    | some x => exact Jet.coordinate x he (hα x h)
  obtain ⟨X,hX,hx⟩ := hx
  obtain ⟨Y,hY,hy⟩ := Jet.of_geometric hu hw hy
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

#print axioms system_majorant
end Buchi.S4.Window.NF.RR
