import FourCovers
import FourPivot

/-! Nonboundary intersections lie at one of five distinguished directions.
The diagonal is the projected tangent at the pivot; each other direction
is the image obtained by reversing one of its four signs. -/
namespace Buchi.S2.FourBranch
noncomputable section
open FourKind FourContacts
variable {K ι : Type} [Field K] [CharZero K] [DecidableEq K] [Fintype ι]

/- Without one of the five directions the value prescriptions are
vacuous. Testing them with 0 and 1 then forces all five contacts to vanish. -/
omit [DecidableEq K] in
private theorem nonboundary_axes (P : ι → FourBranch K)
    (hm : Degree P (degree P)) (hq : MinorBound P) (hw : ∀ i, (P i).w ≠ 0)
    (a b c d : Mark)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1)
    (i : ι) (hzero : mult P i = 0) (hpos : (intersection P a b c d i).toNat ≠ 0)
    (hn : ¬ isDiagonal (P i) a b c d) :
    let h := (P i).quad a b c d
    let x := (P i).xy a b h
    let y := (P i).xy a c h
    let z := (P i).xy a d h
    (x = y ∧ x = z) ∨ (y = 0 ∧ z = 0) ∨ (z = 0 ∧ x = 0) ∨ (x = 0 ∧ y = 0) := by
  dsimp only
  by_contra hh
  have hd : Directions (P i) a b c d (0:ℤ) 1 := by
    exact ⟨fun e f => (hh (.inl ⟨e,f⟩)).elim,
      fun e f => (hh (.inr (.inl ⟨e,f⟩))).elim,
      fun e f => (hh (.inr (.inr (.inl ⟨e,f⟩)))).elim,
      fun e f => (hh (.inr (.inr (.inr ⟨e,f⟩)))).elim,
      fun e f => (hn ⟨e,f⟩).elim⟩
  obtain ⟨e,f,g,h,j⟩ := (P i).directions_hit a b c d 0 1 hab hac had hbc hbd hcd hd
  have hs (a b c d : Mark) : (0:ℤ) ≠ signed 1 a b c d := by
    unfold signed parity
    split <;> norm_num
  have h0 {a b c d : Mark} (he : 0 < (P i).quad a b c d → (0:ℤ) = signed 1 a b c d) :
      (P i).quad a b c d = 0 := Nat.eq_zero_of_not_pos (fun h => hs _ _ _ _ (he h))
  apply hpos
  rw [intersection,cubic_order P hm hq hw a b c d hab hac had hbc hbd hcd i,
    hzero,h0 e,h0 f,h0 g,h0 h,h0 j]
  norm_num

private theorem sign_flips {G : Type} [AddCommGroup G] (T : G) (a b c d : Mark) :
    signed T (opp a) b c d = -signed T a b c d ∧
    signed T a (opp b) c d = -signed T a b c d ∧
    signed T a b (opp c) d = -signed T a b c d ∧
    signed T a b c (opp d) = -signed T a b c d := by
  simp only [signed,opp,parity,Bool.not_xor,Bool.xor_not]
  cases (a.2 ^^ b.2 ^^ c.2 ^^ d.2) <;> simp

theorem covers_nonboundary (P : ι → FourBranch K)
    (hm : Degree P (degree P)) (hq : MinorBound P) (hw : ∀ i, (P i).w ≠ 0)
    (r : FourKind) (a b c d : Mark) (hwn : FourWindow r a.1 b.1 c.1 d.1)
    (i : ι) (hzero : mult P i = 0) (hpos : (intersection P a b c d i).toNat ≠ 0) :
    ∃ u v w : K, Covers (P i) a b c d u v w ∧ Over r u v w (planePoint P r a b c d i) := by
  classical
  simp only [planePoint,hzero,ne_eq,not_true_eq_false,ite_false]
  by_cases hn : isDiagonal (P i) a b c d
  · obtain ⟨u,v,w,⟨ha,hb,hc⟩,ho⟩ := pivot_over K r a b c d
    rw [ite_eq_left hn]
    exact ⟨u,v,w,.inl ⟨sub_eq_zero.mpr (hb.trans ha.symm),
      sub_eq_zero.mpr (hc.trans ha.symm),sub_eq_zero.mpr ha.symm,hn⟩,ho⟩
  rw [ite_eq_right hn]
  have hj : 1 < r.j := by cases r <;> decide
  have hk : r.j < r.last := by cases r <;> decide
  have hab : a.1 ≠ b.1 := by rcases hwn with h|h <;> omega
  have hac : a.1 ≠ c.1 := by rcases hwn with h|h <;> omega
  have had : a.1 ≠ d.1 := by rcases hwn with h|h <;> omega
  have hbc : b.1 ≠ c.1 := by rcases hwn with h|h <;> omega
  have hbd : b.1 ≠ d.1 := by rcases hwn with h|h <;> omega
  have hcd : c.1 ≠ d.1 := by rcases hwn with h|h <;> omega
  let h := (P i).quad a b c d
  let x := (P i).xy a b h
  let y := (P i).xy a c h
  let z := (P i).xy a d h
  have hx : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := (P i).chart_nonzero a b c d hab hac had
  obtain ⟨s₁,s₂,s₃,s₄⟩ := sign_flips (fourExtend K r r.signPoint) a b c d
  let s := rootSign d.2 (1:K)
  have hp : s - -s ≠ 0 := by unfold s rootSign; split <;> norm_num
  have hm' : -s - s ≠ 0 := by unfold s rootSign; split <;> norm_num
  have flip (j : Mark) (t : K) : rootSign (opp j).2 t = -rootSign j.2 t := by
    rcases j with ⟨_,j⟩
    cases j <;> simp [opp,rootSign]
  rcases nonboundary_axes P hm hq hw a b c d hab hac had hbc hbd hcd i hzero hpos hn with
    ⟨hxy,hxz⟩|⟨hy,hz⟩|⟨hz,hu⟩|⟨hu,hy⟩
  · rw [← s₁]
    obtain ⟨u,v,w,⟨ha,hb,hc⟩,ho⟩ := pivot_over K r (opp a) b c d
    rw [flip,neg_eq_iff_eq_neg] at ha
    have hn' : x ≠ 0 := hx.elim id (fun e => e.elim
      (fun f g => f (hxy.symm.trans g)) (fun f g => f (hxz.symm.trans g)))
    refine ⟨u,v,w,.inr ⟨x/(s - -s),div_ne_zero hn' hp,?_⟩,ho⟩
    simp only [ha,hb,hc]
    exact ⟨(div_mul_cancel₀ x hp).symm,hxy.symm.trans (div_mul_cancel₀ x hp).symm,
      hxz.symm.trans (div_mul_cancel₀ x hp).symm⟩
  · rw [← s₂]
    obtain ⟨u,v,w,⟨ha,hb,hc⟩,ho⟩ := pivot_over K r a (opp b) c d
    rw [flip,neg_eq_iff_eq_neg] at hb
    have hn' : x ≠ 0 := hx.resolve_right (fun e => e.elim (· hy) (· hz))
    refine ⟨u,v,w,.inr ⟨x/(-s - s),div_ne_zero hn' hm',?_⟩,ho⟩
    simp only [ha,hb,hc,sub_self,mul_zero]
    exact ⟨(div_mul_cancel₀ x hm').symm,hy,hz⟩
  · rw [← s₃]
    obtain ⟨u,v,w,⟨ha,hb,hc⟩,ho⟩ := pivot_over K r a b (opp c) d
    rw [flip,neg_eq_iff_eq_neg] at hc
    have hn' : y ≠ 0 := (hx.resolve_left (fun f => f hu)).resolve_right (fun f => f hz)
    refine ⟨u,v,w,.inr ⟨y/(-s - s),div_ne_zero hn' hm',?_⟩,ho⟩
    simp only [ha,hb,hc,sub_self,mul_zero]
    exact ⟨hu,(div_mul_cancel₀ y hm').symm,hz⟩
  · rw [← s₄]
    obtain ⟨u,v,w,⟨ha,hb,hc⟩,ho⟩ := pivot_over K r a b c (opp d)
    rw [flip] at ha hb hc
    have hn' : z ≠ 0 := (hx.resolve_left (fun f => f hu)).resolve_left (fun f => f hy)
    refine ⟨u,v,w,.inr ⟨z/(s - -s),div_ne_zero hn' hp,?_⟩,ho⟩
    simp only [ha,hb,hc,sub_self,mul_zero]
    exact ⟨hu,hy,(div_mul_cancel₀ z hp).symm⟩

#print axioms covers_nonboundary

end
end Buchi.S2.FourBranch
