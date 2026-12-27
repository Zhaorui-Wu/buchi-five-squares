import FourCovers
import FourOver

open PowerSeries
namespace Buchi.S2.FourBranch
noncomputable section
open FourKind
variable {K ι : Type} [Field K] [CharZero K]

theorem boundary_opp {R : FourBranch K} (hw : R.w.constantCoeff = 0)
    {a b : Mark} (hab : a.1 ≠ b.1) (hz : (R.delta a b).constantCoeff = 0) :
    0 < R.dist (opp a) (opp b) := by
  have he : (R.delta (opp a) (opp b)).constantCoeff = 0 := by
    rw [opp_both]
    simp [hw,hz]
  apply Nat.pos_of_ne_zero
  intro h
  have hn : (R.delta (opp a) (opp b)).order ≠ 0 :=
    order_ne_zero_iff_constCoeff_eq_zero.mpr he
  exact hn (by rw [delta,← R.ord_dist (opp a) (opp b) hab,h,Nat.cast_zero])

theorem boundary_cover (P : ι → FourBranch K) (a b c d : Mark)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1)
    (i : ι) (hi : mult P i ≠ 0) (hd : residue P i d.1 ≠ 0) :
    Covers (P i) a b c d (residue P i a.1/residue P i d.1)
      (residue P i b.1/residue P i d.1) (residue P i c.1/residue P i d.1) := by
  let R := P i
  let h := R.quad a b c d
  let z := residue P i d.1
  have hw : R.w.constantCoeff = 0 := at_infinity hi
  have hb : h ≤ R.dist a b := by unfold h quad tri; omega
  have hc : h ≤ R.dist a c := by unfold h quad tri; omega
  have he : h ≤ R.dist a d := by unfold h quad tri; omega
  have hz : z ≠ 0 := hd
  have eq (j : Mark) : (R.root j).constantCoeff =
      z * rootSign j.2 (residue P i j.1 / z) := by
    unfold root rootSign
    split <;> simp only [map_sub,map_neg,map_mul,hw,mul_zero,sub_zero,mul_neg,
      mul_div_cancel₀ _ hz] <;> rfl
  have ed : (R.root d).constantCoeff = z * rootSign d.2 1 := by
    rw [eq,show residue P i d.1 / z = 1 from div_self hz]
  have delta_eq (j : Mark) (haj : a.1 ≠ j.1) (hh : h ≤ R.dist a j) :
      (R.delta a j).constantCoeff = (X^h : K⟦X⟧).constantCoeff * R.xy a j h := by
    exact congrArg PowerSeries.constantCoeff (trim_eq ((R.van_delta a j haj).weaken hh)).symm
      |>.trans (map_mul _ _ _)
  by_cases h0 : h = 0
  · refine .inr ⟨z,hz,?_,?_,?_⟩
    · have hx := delta_eq b hab hb
      rw [delta,map_sub,eq,eq,h0,pow_zero,map_one,one_mul,← mul_sub] at hx
      change R.xy a b h = _
      rw [h0]
      exact hx.symm
    · have hx := delta_eq c hac hc
      rw [delta,map_sub,eq,eq,h0,pow_zero,map_one,one_mul,← mul_sub] at hx
      change R.xy a c h = _
      rw [h0]
      exact hx.symm
    · have hx := delta_eq d had he
      rw [delta,map_sub,ed,eq,h0,pow_zero,map_one,one_mul,← mul_sub] at hx
      change R.xy a d h = _
      rw [h0]
      exact hx.symm
  have hh' (j : Mark) (haj : a.1 ≠ j.1) (hh : h ≤ R.dist a j) :
      (R.delta a j).constantCoeff = 0 := by
    rw [delta_eq j haj hh, map_pow, constantCoeff_X, zero_pow h0, zero_mul]
  have hdg : 0 < R.quad (opp a) (opp b) (opp c) (opp d) := by
    simp only [quad,tri,lt_min_iff]
    exact ⟨⟨boundary_opp hw hab (hh' b hab hb),boundary_opp hw hac (hh' c hac hc)⟩,
      boundary_opp hw had (hh' d had he)⟩
  refine .inl ⟨?_,?_,?_,?_,?_⟩
  · have hδ := hh' b hab hb
    rw [delta,map_sub,eq,eq,← mul_sub] at hδ
    exact (mul_eq_zero.mp hδ).resolve_left hz
  · have hδ := hh' c hac hc
    rw [delta,map_sub,eq,eq,← mul_sub] at hδ
    exact (mul_eq_zero.mp hδ).resolve_left hz
  · have hδ := hh' d had he
    rw [delta,map_sub,ed,eq,← mul_sub] at hδ
    exact (mul_eq_zero.mp hδ).resolve_left hz
  · exact R.xy_diag a b c hab hac _ hb hc (R.diagonal_order a b c d hab hac hbc hdg)
  · apply R.xy_diag a b d hab had _ hb he
    unfold h
    rw [R.quad34] at hdg ⊢
    exact R.diagonal_order a b d c hab had hbd hdg

theorem covers_boundary [DecidableEq K] (P : ι → FourBranch K) (r : FourKind)
    (a b c d : Mark) (hw : FourWindow r a.1 b.1 c.1 d.1)
    (i : ι) (hi : mult P i ≠ 0) (hd : residue P i d.1 ≠ 0) :
    ∃ u v w : K, Covers (P i) a b c d u v w ∧ Over r u v w (planePoint P r a b c d i) := by
  have hj : 1 < r.j := by cases r <;> decide
  have hk : r.j < r.last := by cases r <;> decide
  have hcov := boundary_cover P a b c d (by rcases hw with h|h <;> omega)
    (by rcases hw with h|h <;> omega) (by rcases hw with h|h <;> omega)
    (by rcases hw with h|h <;> omega) (by rcases hw with h|h <;> omega) i hi hd
  have hs (f : Fin 5) : (residue P i f)^2 =
      (P i).u.constantCoeff + f.val*(P i).v.constantCoeff := by
    simpa [residue, at_infinity hi] using congrArg PowerSeries.constantCoeff ((P i).eqn f)
  have hh : ∃ t : K, (residue P i b.1)^2 = (residue P i a.1)^2 + t ∧
      (residue P i c.1)^2 = (residue P i a.1)^2 + r.j*t ∧
      (residue P i d.1)^2 = (residue P i a.1)^2 + r.last*t := by
    by_cases hv : (P i).v.constantCoeff = 0
    · exact ⟨0, by simp [hs,hv]⟩
    obtain ⟨t,_,ht⟩ := hw.squares _ _ hv (residue P i) hs
    exact ⟨t,ht⟩
  obtain ⟨t,ht₁,ht₂,ht₃⟩ := hh
  obtain ⟨hv,hw'⟩ := r.projection _ _ _ _ _ ht₁ ht₂ ht₃
  obtain ⟨x,y,hns,hh,hx,hy⟩ := boundaryPoint_projected P r _ _ _ _ hw i hi hd
  simp only [RingHom.id_apply] at hx hy
  rw [planePoint_eq _ _ _ _ _ _ _ hi]
  refine ⟨_,_,_,hcov,x,y,hns,hh,hx,?_,?_,?_⟩
  · rw [hy]
    field_simp
  · rw [hx]
    field_simp
    linear_combination hv
  · rw [hx]
    field_simp
    linear_combination hw'

#print axioms covers_boundary
end
end Buchi.S2.FourBranch
