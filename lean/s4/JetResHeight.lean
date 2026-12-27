import JetResLocal
import MordellReturnWindow

open NumberField Polynomial
noncomputable section
namespace Buchi.S4.Window.NF.RR.JD
variable {K : Type} [Field K] [NumberField K] {n m d k : ℕ}
  {F U V : K[X][X]} {l : ℝ}

private theorem resCost (hl : 1 ≤ l) (hn : n ≤ B) (hk : k ≤ 6*B^3) (hm : m ≤ 1+2*k*n)
    (hd : d ≤ (1+2*k)*B^2) :
    ((n+m:ℕ):ℝ)*((((n+m:ℕ):ℝ)+1) + (((1:ℕ):ℝ)+1 + ((d:ℝ)+1))) +
      (n*((B:ℝ)^11*l+(B:ℝ)^11*l) + m*((B:ℝ)^7*l)) ≤ (B:ℝ)^13*l := by
  have h0 := zero_le_one.trans hl
  have hm' : m ≤ 14*B^4 := hm.trans ((show 1+2*k*n ≤ 1+2*(6*B^3)*B by gcongr).trans
    (by decide +kernel))
  have hr : n+m ≤ 15*B^4 := (Nat.add_le_add hn hm').trans (by decide +kernel)
  have hd' : d ≤ 13*B^5 := hd.trans ((show (1+2*k)*B^2 ≤ (1+2*(6*B^3))*B^2 by gcongr).trans
    (by decide +kernel))
  have hc : (15*(B:ℝ)^4)*(15*(B:ℝ)^4+1+(1+1+(13*(B:ℝ)^5+1))) +
      (B*((B:ℝ)^11+(B:ℝ)^11)+14*(B:ℝ)^4*(B:ℝ)^7) ≤ (B:ℝ)^13 := by
    exact_mod_cast (by decide +kernel :
      (15*B^4)*(15*B^4+1+(1+1+(13*B^5+1))) + (B*(B^11+B^11)+14*B^4*B^7) ≤ B^13)
  apply le_trans _ (mul_le_mul_of_nonneg_right hc h0)
  rw [add_mul,add_mul (B*((B:ℝ)^11+(B:ℝ)^11)),mul_assoc (B:ℝ),add_mul ((B:ℝ)^11),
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

theorem jetRes_height (hl : 1 ≤ l) (hn : n ≤ B) (hk : k ≤ 6*B^3) (hm : m ≤ 1+2*k*n)
    (df : ∀ i, (F.coeff i).natDegree ≤ (1+2*k)*B^2)
    (du : ∀ i, (U.coeff i).natDegree ≤ (1+2*k)*B^2)
    (dv : ∀ i, (V.coeff i).natDegree ≤ (1+2*k)*B^2)
    (hf : BiBound F ((B:ℝ)^7*l)) (hu : BiBound U ((B:ℝ)^11*l))
    (hv : BiBound V ((B:ℝ)^11*l)) :
    BiBound (jetRes F U V n m) ((B:ℝ)^13*l) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hu⟩ := hu
  obtain ⟨c,hc,hv⟩ := hv
  have h := (((effectiveConv (K := K) (n+m)).mul
    ((effectiveConv 1).mul (effectiveConv ((1+2*k)*B^2)))).pow (n+m)).mul
      (((hb.mul hc).pow n).mul (ha.pow m))
  refine ⟨_,⟨h.one,fun s => (h.mass s).trans (resCost hl hn hk hm le_rfl)⟩,?_⟩
  exact fun p => jetRes_local p n m df du dv (ha.one p) (hb.one p) (hc.one p) (hf p) (hu p) (hv p)

#print axioms jetRes_height
end Buchi.S4.Window.NF.RR.JD
