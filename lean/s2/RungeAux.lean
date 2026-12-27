import RungeRows
import RungeSmall
import RungeDim
import RungeElim
import RungeKernel
import RungeMass
import SingularAbsorb

open MvPolynomial Buchi.S3.Param Buchi.S4 Buchi.S4.Window
namespace Buchi.S2
noncomputable section

private theorem runge_log {H : ℕ} (hh : tower 216 ≤ H) :
    (B:ℝ)^45 * (L (Real.log H)+1) < Real.log H := by
  have h := log_window hh
  have h1 := lambda_one ((dy_pos _).le.trans h)
  have h0 := le_trans zero_le_one h1
  have ht := Real.log_nonneg (Nat.one_le_cast.mpr (tower_pos 210) : (1:ℝ) ≤ tower 210)
  have hb : (B:ℝ)^45 + (B:ℝ)^45 ≤ dy K := by
    apply (add_le_add (pow_le_pow_left₀ (by positivity) B_bound 45)
      (pow_le_pow_left₀ (by positivity) B_bound 45)).trans
    rw [dy_pow,dy_add]
    exact dy_mono (by decide +kernel)
  apply lt_of_le_of_lt _ (absorb h)
  unfold majorant
  iterate 3 apply le_add_of_le_of_nonneg _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) (by positivity : 0 ≤ (B:ℝ)^45)).trans ?_
  rw [mul_add,← add_mul]
  exact mul_le_mul_of_nonneg_right hb h0

theorem runge_size {H : ℕ} (hh : tower 216 ≤ H) {z : ℤ} (hz : (H:ℤ) ≤ z) :
    Real.exp ((B:ℝ)^45 * L (Real.log H)) < (z:ℝ) := by
  have hp := (tower_pos 216).trans_le hh
  have h : (B:ℝ)^45 * L (Real.log H) < Real.log H :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (by positivity)) (runge_log hh)
  have he := Real.exp_lt_exp.mpr h
  rw [Real.exp_log (by exact_mod_cast hp : 0 < (H:ℝ))] at he
  exact he.trans_le (by exact_mod_cast hz)

local notation "liftQ" => MvPolynomial.map (algebraMap ℤ ℚ)

/-- A small integral Runge auxiliary for the preferred half H of any split. -/
theorem runge_aux {F G H : Binary} {l : ℝ} {g h : ℕ}
    (hp : 0 < F.degreeOf 0) (hd : F.totalDegree ≤ B)
    (hc : 1 + coeffLogSup F ≤ l)
    (ht : BoundaryFactors.top F = G*H) (hg : G.IsHomogeneous g) (hh : H.IsHomogeneous h)
    (hg0 : 0 < g) (hh0 : 0 < h) (he : g+h = F.totalDegree) :
    ∃ U V : Binary, ¬ liftQ F ∣ liftQ U ∧ U.totalDegree ≤ B^5 ∧
      (H^(F.totalDegree^2+1)*U-F*V).totalDegree < (F.totalDegree^2+1)*h ∧
      coeffMass U ≤ Real.exp ((B:ℝ)^30*l) ∧ coeffMass V ≤ Real.exp ((B:ℝ)^30*l) := by
  have hd' : (liftQ F).totalDegree = F.totalDegree := by
    unfold totalDegree
    rw [support_map_of_injective F (IsFractionRing.injective ℤ ℚ)]
  have ht' : homogeneousComponent F.totalDegree (liftQ F) = liftQ G * liftQ H := by
    rw [←map_mul, ←ht]
    ext m
    rw [BoundaryFactors.top,coeff_map,coeff_homogeneousComponent,coeff_homogeneousComponent,coeff_map]
    split <;> simp
  obtain ⟨A,Q,ha,had,hq,hsmall⟩ := runge_dim hd' (hg.map _) (hh.map _) hg0 hh0 ht' he
  have hB : 100 ≤ B := by decide +kernel
  have hl := (Singular.source_mass F B l hd hc).1
  have hm : F.totalDegree^2 ≤ B^2 := Nat.pow_le_pow_left hd _
  have hm' := hm.trans (by decide +kernel : B^2 ≤ B^5)
  have hr : F.totalDegree^2+1 ≤ B^5 :=
    (Nat.add_le_add_right hm 1).trans (by decide +kernel : B^2+1 ≤ B^5)
  have hk : (F.totalDegree^2+1)*h ≤ B^5 :=
    (Nat.mul_le_mul (Nat.add_le_add_right hm 1) ((Nat.le_add_left h g).trans (he.le.trans hd))).trans
      (by decide +kernel : (B^2+1)*B ≤ B^5)
  obtain ⟨U,V,hnd,hu,_,he',hmu,hmv⟩ := runge_kernel hB hl hm' hk hr
    (runge_mass_self hd hc) (runge_mass hp hd hc H (by rw [ht]; exact dvd_mul_left H G))
    ha had hq hsmall
  exact ⟨U,V,hnd,hu.trans hm',he',hmu,hmv⟩

#print axioms runge_aux

/-- An integral solution in this height range rules out any factor of
the highest layer that is large in its own homogeneous scale. -/
theorem runge_no_big {F G H : Binary} {l : ℝ} {g h : ℕ} {x z : ℤ}
    (hl : 1 ≤ l) (hi : Irreducible F) (hp : 0 < F.degreeOf 0)
    (hd : F.totalDegree ≤ B) (hc : 1 + coeffLogSup F ≤ l)
    (ht : BoundaryFactors.top F = G*H) (hg : G.IsHomogeneous g) (hh : H.IsHomogeneous h)
    (hg0 : 0 < g) (hh0 : 0 < h) (he : g+h = F.totalDegree)
    (hf : eval ![x,z] F = 0) (hx : |x| ≤ z) (hz : Real.exp ((B:ℝ)^45*l) < (z:ℝ))
    (hlg : (z:ℝ)^h / Real.exp ((B:ℝ)^10*l) ≤ |(eval ![x,z] H:ℝ)|) : False := by
  obtain ⟨U,V,ha,hu,hs,hu',hv'⟩ := runge_aux hp hd hc ht hg hh hg0 hh0 he
  have hb : 100 ≤ B := by decide +kernel
  have hr : F.totalDegree^2+1 ≤ B^5 :=
    (Nat.add_le_add_right (Nat.pow_le_pow_left hd 2) 1).trans (by decide +kernel : B^2+1 ≤ B^5)
  have hm := runge_mass_self hd hc
  have ht' := runge_mass hp hd hc H (by rw [ht]; exact dvd_mul_left H G)
  have he' := runge_small hb hl hr hm ht' hu' hv' hx hz hf hs hlg
  have hm' : coeffMass F ≤ Real.exp ((B:ℝ)^30*l) :=
    hm.trans <| Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by decide +kernel : B^5 ≤ B^30)) (zero_le_one.trans hl)
  have hz' : 0 < z := by exact_mod_cast (Real.exp_pos _).trans hz
  exact hz.not_ge (runge_elim hb hl hi hp ha (hd.trans (by decide +kernel)) hu hm' hu' hf he' hz')

#print axioms runge_no_big
end
end Buchi.S2
