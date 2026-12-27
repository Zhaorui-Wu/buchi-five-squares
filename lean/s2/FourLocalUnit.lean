import FourLocalScore

open PowerSeries
namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K] [CharZero K] (P : FourBranch K)

theorem pivot_unique (a b : Mark) (ha : (P.val a).constantCoeff ≠ 0)
    (hb : 0 < P.dist (opp a) b) : P.dist a b = 0 := by
  by_contra! hn
  have h := P.residue_eq a b (by omega)
  have h' := P.residue_eq (opp a) b hb
  have he := congrArg PowerSeries.constantCoeff (P.opp_delta a b)
  simp only [delta,map_sub,map_add,map_mul,map_ofNat] at he
  apply ha
  linear_combination (h'-h-he)/2

theorem van_unit (a b c d : Mark) (ha : (P.val a).constantCoeff ≠ 0)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1) :
    Van (P.minor a b c d) (P.score a b c d) := by
  by_cases hf : P.quad (opp a) b c d = 0
  · exact P.van_regular a b c d ha hab hac had hbc hbd hcd hf
  unfold quad tri at hf
  have hb : 0 < P.dist (opp a) b := by omega
  have hc : 0 < P.dist (opp a) c := by omega
  have hr : P.quad (opp a) (opp b) (opp c) (opp d) = 0 := by
    unfold quad tri
    by_contra hn
    have hb' : 0 < P.dist (opp a) (opp b) := by omega
    have hc' : 0 < P.dist (opp a) (opp c) := by omega
    exact hbc (P.unique_split (opp a) b c hab hb hb' hc hc')
  apply (P.van_flip a b c d hab hac had).weaken
  rw [score,hr]
  simp [quad,tri,P.pivot_unique a b ha hb,P.pivot_unique a c ha hc]

/-- Three different entries cannot all vanish at a geometric branch:
    the residual quadratic would have three roots. -/
theorem val_exists (a b c : Mark) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1)
    (hbc : b.1 ≠ c.1) :
    (P.val a).constantCoeff ≠ 0 ∨ (P.val b).constantCoeff ≠ 0 ∨
    (P.val c).constantCoeff ≠ 0 := by
  by_contra! hh
  obtain ⟨ha,hb,hc⟩ := hh
  let U := P.u.constantCoeff
  let V := P.v.constantCoeff
  let W := P.w.constantCoeff
  have hz (d : Mark) (hd : (P.val d).constantCoeff = 0) :
      U + d.1.val * V + (d.1.val:K)^2*W^2 = 0 := by
    have he := congrArg PowerSeries.constantCoeff ((P.root_sq d).trans (P.eqn d.1))
    unfold val at hd
    rw [map_pow,hd] at he
    simpa [U,V,W] using he.symm
  have step (i j : Mark) (hi : (P.val i).constantCoeff = 0)
      (hj : (P.val j).constantCoeff = 0) (hne : i.1 ≠ j.1) :
      V + ((i.1.val:K) + j.1.val)*W^2 = 0 := by
    have hn : (i.1.val:K)-j.1.val ≠ 0 :=
      sub_ne_zero.mpr (fun he => hne (Fin.ext (Nat.cast_injective (R := K) he)))
    apply mul_left_cancel₀ hn
    linear_combination hz i hi - hz j hj
  have hn : (b.1.val:K)-c.1.val ≠ 0 :=
    sub_ne_zero.mpr (fun he => hbc (Fin.ext (Nat.cast_injective (R := K) he)))
  have hw : W^2 = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination step a b ha hb hab - step a c ha hc hac
  have hv : V = 0 := by simpa [hw] using step a b ha hb hab
  have hu : U = 0 := by simpa [hw,hv] using hz a ha
  have hw' : P.w.constantCoeff = 0 := eq_zero_of_pow_eq_zero hw
  obtain ⟨i,hi⟩ := P.free.resolve_left (not_not.mpr hw')
  have he := congrArg PowerSeries.constantCoeff (P.eqn i)
  unfold U at hu
  unfold V at hv
  simp [hu,hv,hw'] at he
  exact hi he

#print axioms val_exists
end
end Buchi.S2.FourBranch
