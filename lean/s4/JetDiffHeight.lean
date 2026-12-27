import JetResRoot
import JetResFinal
import JetDiffBound
import JetDiffCalc

/-!
Finite jets do not need an all-orders Eisenstein bound. For a separable
equation, eliminate the ordinate from the equation and the identity
V·z=U for the normalized derivative. The first nonzero base coefficient
of the eliminant bounds the constant term of z, including on ramified
fibres where direct specialization at zero would lose the equation.
-/
open Polynomial NumberField MordellPlaneCurves.AbcStatement
namespace Buchi.S4.Window.NF.RR.JD
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n k : ℕ} {l : ℝ}
  {F : K[X][X]} {y : PowerSeries K}

theorem coeff_height (hn : 0 < n) (hB : n ≤ B) (hf : F.Monic)
    (hb : Box F n (B^2)) (hdeg : F.natDegree = n)
    (hs : (F.map (algebraMap K[X] (FractionRing K[X]))).Separable)
    (hy : atBranch y F = 0) (hl : 1 ≤ l) (hF : BiBound F ((B:ℝ)^7*l))
    (hk : k ≤ 6*B^3) : absoluteLogHeight (PowerSeries.coeff k y) ≤ (B:ℝ)^14*l := by
  have hc : IsCoprime (F.map (algebraMap K[X] (FractionRing K[X])))
      ((V F k).map (algebraMap K[X] (FractionRing K[X]))) := by
    unfold V
    rw [← map_natCast (Polynomial.C : K[X] →+* K[X][X])]
    exact jetRes_derivative_coprime _ (by exact_mod_cast Nat.factorial_ne_zero k) _ hs
  obtain ⟨z,hz,he⟩ := V_chain hy k
  obtain ⟨j,q,hq,hqn,hc',he'⟩ := jetRes_specialize hf hdeg hn (hb.U k).y (hb.V k).y hc y z hy hz
  obtain ⟨hu,hv⟩ := boundsUV hk hl (hb.mono hB le_rfl) hF
  have hdx : ∀ i,(F.coeff i).natDegree ≤ (1+2*k)*B^2 :=
    fun i => (hb.x i).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hR := jetRes_height hl hB hk (le_refl (1+2*k*n)) hdx (hb.U k).x (hb.V k).x hF hu hv
  rw [← he]
  exact jetRes_root hl hR hq he' (hqn.trans hB) hc'

#print axioms coeff_height
end
end Buchi.S4.Window.NF.RR.JD
