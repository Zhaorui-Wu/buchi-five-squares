import ParamSharpJets
import JetResFinal
import JetDiffCalc

open Polynomial NumberField MordellPlaneCurves.AbcStatement
namespace Buchi.S4.Window.NF.RR.Sharp
open JD
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n k m d : ℕ} {l : ℝ}
  {F : K[X][X]} {y : PowerSeries K}

private theorem resCost (hl : 1 ≤ l) (hn : n ≤ B) (hk : k ≤ 6*B^3) (hm : m ≤ 1+2*k*n)
    (hd : d ≤ (1+2*k)*B^2) :
    ((n+m:ℕ):ℝ)*((((n+m:ℕ):ℝ)+1) + (((1:ℕ):ℝ)+1 + ((d:ℝ)+1))) +
      (n*(300*(B:ℝ)^9*l+300*(B:ℝ)^9*l) + m*((2*(B:ℝ)^6)*l)) ≤ 900*(B:ℝ)^10*l := by
  have h0 := zero_le_one.trans hl
  have hm' : m ≤ 14*B^4 := hm.trans ((show 1+2*k*n ≤ 1+2*(6*B^3)*B by gcongr).trans
    (by decide +kernel))
  have hr : n+m ≤ 15*B^4 := (Nat.add_le_add hn hm').trans (by decide +kernel)
  have hd' : d ≤ 13*B^5 := hd.trans ((show (1+2*k)*B^2 ≤ (1+2*(6*B^3))*B^2 by gcongr).trans
    (by decide +kernel))
  have hc : (15*(B:ℝ)^4)*(15*(B:ℝ)^4+1+(1+1+(13*(B:ℝ)^5+1))) +
      (B*(300*(B:ℝ)^9+300*(B:ℝ)^9)+14*(B:ℝ)^4*(2*(B:ℝ)^6)) ≤ 900*(B:ℝ)^10 := by
    exact_mod_cast (by decide +kernel :
      (15*B^4)*(15*B^4+1+(1+1+(13*B^5+1))) + (B*(300*B^9+300*B^9)+14*B^4*(2*B^6)) ≤ 900*B^10)
  apply le_trans _ (mul_le_mul_of_nonneg_right hc h0)
  rw [add_mul,add_mul (B*(300*(B:ℝ)^9+300*(B:ℝ)^9)),mul_assoc (B:ℝ),add_mul (300*(B:ℝ)^9),
      mul_assoc (14*(B:ℝ)^4)]
  have hr' : ((n+m:ℕ):ℝ) ≤ 15*(B:ℝ)^4 := by exact_mod_cast hr
  have he : (d:ℝ) ≤ 13*(B:ℝ)^5 := by exact_mod_cast hd'
  have hf : (m:ℝ) ≤ 14*(B:ℝ)^4 := by exact_mod_cast hm'
  have hg : (n:ℝ) ≤ B := Nat.cast_le.mpr hn
  rw [Nat.cast_one]
  apply add_le_add
  · apply le_trans _ (le_mul_of_one_le_right (by positivity) hl)
    gcongr
  · gcongr

/-- A scalar height budget small enough to sum over an entire truncation
and then take the integer kernel. No division at the branch point. -/
theorem coeff_height (hn : 0 < n) (hB : n ≤ B) (hf : F.Monic)
    (hb : Box F n (B^2)) (hdeg : F.natDegree = n)
    (hs : (F.map (algebraMap K[X] (FractionRing K[X]))).Separable)
    (hy : atBranch y F = 0) (hl : 1 ≤ l) (hF : BiBound F (2*(B:ℝ)^6*l))
    (hk : k ≤ 6*B^3) : absoluteLogHeight (PowerSeries.coeff k y) ≤ 1000*(B:ℝ)^10*l := by
  have hc : IsCoprime (F.map (algebraMap K[X] (FractionRing K[X])))
      ((V F k).map (algebraMap K[X] (FractionRing K[X]))) := by
    unfold V
    rw [← map_natCast (Polynomial.C : K[X] →+* K[X][X])]
    exact jetRes_derivative_coprime _ (by exact_mod_cast Nat.factorial_ne_zero k) _ hs
  obtain ⟨z,hz,he⟩ := V_chain hy k
  obtain ⟨j,q,hq,hqn,hc',he'⟩ := jetRes_specialize hf hdeg hn (hb.U k).y (hb.V k).y hc y z hy hz
  obtain ⟨w,hw,hu,hv⟩ := derivatives hk hl (hb.mono hB le_rfl) hF
  obtain ⟨a,ha,hF⟩ := hF
  have hdx : ∀ i,(F.coeff i).natDegree ≤ (1+2*k)*B^2 :=
    fun i => (hb.x i).trans (Nat.le_mul_of_pos_left _ (by omega))
  let m := 1+2*k*n
  have h := (((effectiveConv (K := K) (n+m)).mul
    ((effectiveConv 1).mul (effectiveConv ((1+2*k)*B^2)))).pow (n+m)).mul
      (((hw.mul hw).pow n).mul (ha.pow m))
  have hR := h.mono (resCost hl hB hk le_rfl le_rfl)
  rw [← he]
  have hz' : Polynomial.aeval z.constantCoeff q = 0 := by simpa using he'
  apply (rootHeight hR hq hz' (fun p i => ?_)).trans
  · have h₁ : 900*(B:ℝ)^10 + (B+1) ≤ 1000*(B:ℝ)^10 :=
      by exact_mod_cast (by decide +kernel : 900*B^10 + (B+1) ≤ 1000*B^10)
    apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hl))
    rw [add_mul]
    exact add_le_add le_rfl ((add_le_add (Nat.cast_le.mpr (hqn.trans hB)) le_rfl).trans
      (le_mul_of_one_le_right (by positivity) hl))
  · simpa [hc'] using
      jetRes_local p n m hdx (hb.U k).x (hb.V k).x (ha.one p) (hw.one p) (hw.one p)
        (hF p) (hu p) (hv p) i j

#print axioms coeff_height
end
end Buchi.S4.Window.NF.RR.Sharp
