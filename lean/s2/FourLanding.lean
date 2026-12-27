import FourBranchPlane

/-! The values on the boundary and at the five exceptional directions.
The same direction may be counted both by a zero of w and by a sign
contact. We use the leading terms of the divided square relations to
verify that both prescriptions give the same elliptic point. -/
open PowerSeries WeierstrassCurve
namespace Buchi.S2.FourBranch
open FourContacts FourKind
noncomputable section
variable {K ι : Type} [Field K] [CharZero K]

theorem boundary_coordinates (P : ι → FourBranch K) (r : FourKind)
    (i j k l : Fin 5) (hw : FourWindow r i j k l) (n : ι) (hn : mult P n ≠ 0)
    (hl : residue P n l ≠ 0) :
    (r.curveOver K).Nonsingular (r.k * (residue P n i / residue P n l)^2)
      (r.ell * residue P n i * residue P n j * residue P n k / (residue P n l)^3) := by
  have hs (a : Fin 5) : (residue P n a)^2 =
      (P n).u.constantCoeff + a.val * (P n).v.constantCoeff := by
    simpa [residue, at_infinity hn] using congrArg PowerSeries.constantCoeff ((P n).eqn a)
  have hh : ∃ t : K, (residue P n j)^2 = (residue P n i)^2 + t ∧
      (residue P n k)^2 = (residue P n i)^2 + r.j*t ∧
      (residue P n l)^2 = (residue P n i)^2 + r.last*t := by
    by_cases hv : (P n).v.constantCoeff = 0
    · exact ⟨0, by simp [hs,hv]⟩
    obtain ⟨t,_,ht⟩ := hw.squares _ _ hv (residue P n) hs
    exact ⟨t,ht⟩
  obtain ⟨t,hj,hk,hl'⟩ := hh
  have h := r.cubic _ _ _ _ t hj hk hl' hl
  let : (r.curveOver K).IsElliptic :=
    inferInstanceAs (r.curve.map (algebraMap ℚ K)).IsElliptic
  rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
  dsimp at h
  simp [curveOver,curve]
  linear_combination h

def boundaryPoint (P : ι → FourBranch K) (r : FourKind) (i j k l : Fin 5)
    (n : ι) : (r.curveOver K).Point := by
  classical
  exact if h : FourWindow r i j k l ∧ mult P n ≠ 0 ∧ residue P n l ≠ 0 then
    .some _ _ (boundary_coordinates P r i j k l h.1 n h.2.1 h.2.2) else 0

theorem boundaryPoint_projected (P : ι → FourBranch K) (r : FourKind)
    (i j k l : Fin 5) (hw : FourWindow r i j k l) (n : ι) (hn : mult P n ≠ 0)
    (hl : residue P n l ≠ 0) :
    Projected P (RingHom.id K) r i j k l n (boundaryPoint P r i j k l n) := by
  rw [boundaryPoint,dite_eq_left (And.intro hw (And.intro hn hl))]
  exact ⟨_,_,_,rfl,rfl,rfl⟩

private theorem rational_parity (r : FourKind) (a b c d : Bool) :
    ∃ h : r.curve.Nonsingular (r.k * (signQ a / signQ d)^2)
        (r.ell * signQ a * signQ b * signQ c / (signQ d)^3),
      parity r.signPoint a b c d = .some _ _ h := by
  have hs := r.cubic (signQ a) (signQ b) (signQ c) (signQ d) 0
    (by simp [signQ_sq]) (by simp [signQ_sq]) (by simp [signQ_sq])
    (by cases d <;> norm_num [signQ])
  refine ⟨Affine.equation_iff_nonsingular.mp ((r.curve_eq _ _).mpr hs),?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [parity,signQ,signPoint,Affine.Point.mk,Affine.Point.neg_some,Affine.negY,curve] <;> ring

theorem projected_signed [DecidableEq K] (P : ι → FourBranch K) (r : FourKind)
    (a b c d : Mark) (n : ι) (hn : mult P n ≠ 0)
    (hl : residue P n d.1 ≠ 0)
    {p : (r.curveOver K).Point} (hp : Projected P (RingHom.id K) r a.1 b.1 c.1 d.1 n p)
    (hb : ((P n).root b).constantCoeff = ((P n).root a).constantCoeff)
    (hc : ((P n).root c).constantCoeff = ((P n).root a).constantCoeff)
    (hd : ((P n).root d).constantCoeff = ((P n).root a).constantCoeff) :
    p = signed (fourExtend K r r.signPoint) a b c d := by
  let t := ((P n).root a).constantCoeff
  have hh (m : Mark) (he : ((P n).root m).constantCoeff = t) :
      residue P n m.1 = (signQ m.2 : K) * t := by
    rw [← he]
    rcases m with ⟨i, s⟩
    cases s <;> simp [residue,signQ,root,at_infinity hn]
  have ht : t ≠ 0 := fun hz => hl (by rw [hh d hd,hz,mul_zero])
  obtain ⟨h,hp'⟩ := rational_parity r a.2 b.2 c.2 d.2
  have he : signed (fourExtend K r r.signPoint) a b c d =
      fourExtend K r (parity r.signPoint a.2 b.2 c.2 d.2) := by
    unfold signed parity
    split <;> simp
  obtain ⟨x,y,hxy,rfl,hx,hy⟩ := hp
  rw [he,hp']
  let f := Algebra.ofId ℚ K
  change Affine.Point.some x y hxy = Affine.Point.some (f _) (f _) _
  rw [Affine.Point.some.injEq]
  simp only [RingHom.id_apply,hh a rfl,hh b hb,hh c hc,hh d hd] at hx hy
  constructor
  · rw [hx,mul_div_mul_right _ _ ht]
    simp [f]
  · rw [hy,mul_pow,show (r.ell:K)*(signQ a.2*t)*(signQ b.2*t)*(signQ c.2*t) =
        r.ell*signQ a.2*signQ b.2*signQ c.2*t^3 by ring,
        mul_div_mul_right _ _ (pow_ne_zero 3 ht)]
    simp [f]

section differential
variable (R : FourBranch K)

private theorem leading_delta (a b : Mark) (hab : a.1 ≠ b.1)
    (h : ℕ) (hb : h ≤ R.dist a b) :
    (R.root b).constantCoeff = (R.root a).constantCoeff +
      (X ^ h : K⟦X⟧).constantCoeff * R.xy a b h := by
  have he := congrArg PowerSeries.constantCoeff (trim_eq ((R.van_delta a b hab).weaken hb))
  rw [map_mul,delta,map_sub] at he
  unfold xy delta
  rw [he]
  ring

private theorem leading_common (a b c : Mark) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1)
    (h : ℕ) (hb : h ≤ R.dist a b) (hc : h ≤ R.dist a c)
    (hw : R.w.constantCoeff = 0) :
    (stepR a c).constantCoeff * (R.xy a b h * ((R.root a).constantCoeff + (R.root b).constantCoeff)) =
      (stepR a b).constantCoeff * (R.xy a c h * ((R.root a).constantCoeff + (R.root c).constantCoeff)) := by
  have he :
      stepR a c * (trim (R.delta a b) h * (2 * R.val a + R.delta a b + 2 * stepR a b * R.w)) =
        stepR a b * (trim (R.delta a c) h * (2 * R.val a + R.delta a c + 2 * stepR a c * R.w)) := by
    apply mul_left_cancel₀ (pow_ne_zero h (X_ne_zero (R := K)))
    rw [mul_left_comm (X^h) (stepR a c),← mul_assoc (X^h),
        trim_eq ((R.van_delta a b hab).weaken hb),
        mul_left_comm (X^h) (stepR a b),← mul_assoc (X^h),
        trim_eq ((R.van_delta a c hac).weaken hc)]
    linear_combination stepR a c * R.common a b - stepR a b * R.common a c
  have ht := congrArg PowerSeries.constantCoeff he
  simp only [map_mul,map_add,map_ofNat,hw,mul_zero,add_zero] at ht
  have hs (j : Mark) : 2 * (R.val a).constantCoeff + (R.delta a j).constantCoeff =
      (R.root a).constantCoeff + (R.root j).constantCoeff := by
    simp only [val,delta,map_add,map_mul,map_sub,hw,mul_zero]
    ring
  rw [hs,hs] at ht
  exact ht

omit [CharZero K] in
private theorem leading_cases (A B C D x y z f i j k : K)
    (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hx : B = A + f*x) (hy : C = A + f*y) (hz : D = A + f*z)
    (hxy : j * (x * (A+B)) = i * (y * (A+C)))
    (hxz : k * (x * (A+B)) = i * (z * (A+D))) :
    (x = y → x = z → B = -A ∧ C = -A ∧ D = -A) ∧
    (y = 0 → z = 0 → B = -A ∧ C = A ∧ D = A) ∧
    (z = 0 → x = 0 → B = A ∧ C = -A ∧ D = A) ∧
    (x = 0 → y = 0 → B = A ∧ C = A ∧ D = -A) ∧
    (i*y = j*x → i*z = k*x → B = A ∧ C = A ∧ D = A) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h1 h2
    subst y z
    have nx : x ≠ 0 := by tauto
    have hbc : B = C := hx.trans hy.symm
    have hbd : B = D := hx.trans hz.symm
    rw [← hbc] at hxy
    have ht := (mul_eq_zero.mp (show (j-i)*(x*(A+B)) = 0 by rw [sub_mul,hxy,sub_self])).resolve_left
      (sub_ne_zero.mpr hij.symm)
    have hh := (mul_eq_zero.mp ht).resolve_left nx
    have he : B = -A := by linear_combination hh
    exact ⟨he,hbc.symm.trans he,hbd.symm.trans he⟩
  · rintro rfl rfl
    have nx : x ≠ 0 := by simpa using hn
    rw [zero_mul,mul_zero] at hxy
    have he := (mul_eq_zero.mp ((mul_eq_zero.mp hxy).resolve_left hj)).resolve_left nx
    exact ⟨by linear_combination he,by simpa using hy,by simpa using hz⟩
  · rintro rfl rfl
    have ny : y ≠ 0 := by simpa using hn
    rw [zero_mul,mul_zero] at hxy
    have he := (mul_eq_zero.mp ((mul_eq_zero.mp hxy.symm).resolve_left hi)).resolve_left ny
    exact ⟨by simpa using hx,by linear_combination he,by simpa using hz⟩
  · rintro rfl rfl
    have nz : z ≠ 0 := by simpa using hn
    rw [zero_mul,mul_zero] at hxz
    have he := (mul_eq_zero.mp ((mul_eq_zero.mp hxz.symm).resolve_left hi)).resolve_left nz
    exact ⟨by simpa using hx,by simpa using hy,by linear_combination he⟩
  intro h1 h2
  have nx : x ≠ 0 := by
    intro h
    rw [h,mul_zero] at h1 h2
    exact hn.elim (· h) (fun hh => hh.elim
      (fun hne => hne ((mul_eq_zero.mp h1).resolve_left hi))
      (fun hne => hne ((mul_eq_zero.mp h2).resolve_left hi)))
  have neq : x ≠ y := fun h => hij (mul_right_cancel₀ nx (by rwa [← h] at h1))
  rw [← mul_assoc,← mul_assoc i,h1] at hxy
  have hbc := add_left_cancel (mul_left_cancel₀ (mul_ne_zero hj nx) hxy)
  have hf : f = 0 := (mul_eq_zero.mp
      (show f*(x-y) = 0 by linear_combination hy - hx + hbc)).resolve_right (sub_ne_zero.mpr neq)
  simp [hx,hy,hz,hf]

end differential

variable [DecidableEq K]

def isDiagonal (R : FourBranch K) (a b c d : Mark) : Prop :=
  let h := R.quad a b c d
  (stepR a b).constantCoeff * R.xy a c h = (stepR a c).constantCoeff * R.xy a b h ∧
    (stepR a b).constantCoeff * R.xy a d h = (stepR a d).constantCoeff * R.xy a b h

def planePoint (P : ι → FourBranch K) (r : FourKind) (a b c d : Mark)
    (n : ι) : (r.curveOver K).Point := by
  classical
  let T := fourExtend K r r.signPoint
  exact if mult P n ≠ 0 then boundaryPoint P r a.1 b.1 c.1 d.1 n
    else if isDiagonal (P n) a b c d then signed T a b c d else -signed T a b c d

theorem planePoint_eq (P : ι → FourBranch K) (r : FourKind) (a b c d : Mark)
    (n : ι) (hn : mult P n ≠ 0) :
    planePoint P r a b c d n = boundaryPoint P r a.1 b.1 c.1 d.1 n := by
  simp only [planePoint, ite_eq_left hn]

omit [DecidableEq K] in
private theorem raw_step (a b : Mark) (hab : a.1 ≠ b.1) :
    (stepR a b : K⟦X⟧).constantCoeff ≠ 0 := by
  rw [stepR,map_sub,map_natCast,map_natCast]
  exact sub_ne_zero.mpr fun h => hab (Fin.ext (Nat.cast_injective h.symm))

omit [DecidableEq K] in
private theorem step_diff (a b c : Mark) (hbc : b.1 ≠ c.1) :
    (stepR a b : K⟦X⟧).constantCoeff ≠ (stepR a c).constantCoeff := by
  simp only [stepR,map_sub,map_natCast]
  exact fun h => hbc (Fin.ext (Nat.cast_injective (sub_left_inj.mp h)))

omit [DecidableEq K] in
private theorem direct_nonboundary {G : Type} [AddCommGroup G] (R : FourBranch K)
    (a b c d : Mark) (T : G)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hbc : b.1 ≠ c.1)
    [Decidable (isDiagonal R a b c d)] :
    Directions R a b c d (if isDiagonal R a b c d then signed T a b c d else -signed T a b c d) T := by
  have nn := R.chart_nonzero a b c d hab hac had
  have hi := raw_step (K := K) a b hab
  have he := step_diff (K := K) a b c hbc
  let h := R.quad a b c d
  let x := R.xy a b h
  let y := R.xy a c h
  let z := R.xy a d h
  have signs : signed T (opp a) b c d = -signed T a b c d ∧
      signed T a (opp b) c d = -signed T a b c d ∧
      signed T a b (opp c) d = -signed T a b c d ∧
      signed T a b c (opp d) = -signed T a b c d ∧
      signed T (opp a) (opp b) (opp c) (opp d) = signed T a b c d := by
    rcases a with ⟨i,s⟩
    rcases b with ⟨j,t⟩
    rcases c with ⟨k,u⟩
    rcases d with ⟨l,v⟩
    cases s <;> cases t <;> cases u <;> cases v <;> simp [signed,opp,parity]
  obtain ⟨s₁,s₂,s₃,s₄,s₅⟩ := signs
  unfold Directions
  rw [s₁,s₂,s₃,s₄,s₅]
  by_cases hd : isDiagonal R a b c d
  · rw [ite_eq_left hd]
    have hnx : x ≠ 0 := by
      intro hx
      have hy : y = 0 := (mul_eq_zero.mp (hd.1.trans (by rw [show R.xy a b h = 0 from hx,mul_zero]))).resolve_left hi
      have hz : z = 0 := (mul_eq_zero.mp (hd.2.trans (by rw [show R.xy a b h = 0 from hx,mul_zero]))).resolve_left hi
      exact nn.elim (· hx) (fun h => h.elim (· hy) (· hz))
    have hny : y ≠ 0 := fun hy => mul_ne_zero (raw_step (K := K) a c hac) hnx
      (hd.1.symm.trans (by rw [show R.xy a c h = 0 from hy,mul_zero]))
    have hne : x ≠ y := fun hxy => he (mul_right_cancel₀ hnx
      (show (stepR a b).constantCoeff*x = (stepR a c).constantCoeff*x from
        (congrArg ((stepR a b).constantCoeff * ·) hxy).trans hd.1))
    exact ⟨fun h _ => (hne h).elim,fun h _ => (hny h).elim,
      fun _ h => (hnx h).elim,fun h _ => (hnx h).elim,fun _ _ => rfl⟩
  rw [ite_eq_right hd]
  exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun h₁ h₂ => (hd ⟨h₁,h₂⟩).elim⟩

theorem planePoint_directions (P : ι → FourBranch K) (r : FourKind)
    (a b c d : Mark) (hw : FourWindow r a.1 b.1 c.1 d.1)
    (hnz : ∀ n, mult P n ≠ 0 → residue P n d.1 ≠ 0) (n : ι) :
    Directions (P n) a b c d (planePoint P r a b c d n) (fourExtend K r r.signPoint) := by
  have hj : 1 < r.j := by cases r <;> decide
  have hk : r.j < r.last := by cases r <;> decide
  have hab : a.1 ≠ b.1 := by rcases hw with h|h <;> omega
  have hac : a.1 ≠ c.1 := by rcases hw with h|h <;> omega
  have had : a.1 ≠ d.1 := by rcases hw with h|h <;> omega
  have hbc : b.1 ≠ c.1 := by rcases hw with h|h <;> omega
  by_cases hn : mult P n ≠ 0
  · rw [planePoint_eq _ _ _ _ _ _ _ hn]
    have hp := boundaryPoint_projected P r _ _ _ _ hw n hn (hnz n hn)
    have h₀ := at_infinity hn
    let R := P n
    let h := R.quad a b c d
    have hb : h ≤ R.dist a b := by unfold h quad tri; omega
    have hc : h ≤ R.dist a c := by unfold h quad tri; omega
    have hd : h ≤ R.dist a d := by unfold h quad tri; omega
    obtain ⟨u,v,w,x,y⟩ := leading_cases _ _ _ _ _ _ _ _ _ _ _
      (R.chart_nonzero a b c d hab hac had) (raw_step a b hab) (raw_step a c hac)
      (step_diff a b c hbc) (leading_delta R a b hab h hb)
      (leading_delta R a c hac h hc) (leading_delta R a d had h hd)
      (leading_common R a b c hab hac h hb hc h₀) (leading_common R a b d hab had h hb hd h₀)
    have flip (t : Mark) :
        ((P n).root (opp t)).constantCoeff = -((P n).root t).constantCoeff := by
      rcases t with ⟨i,s⟩
      cases s <;> simp [opp,root,h₀]
    refine ⟨fun he hf => ?_,fun he hf => ?_,fun he hf => ?_,fun he hf => ?_,fun he hf => ?_⟩
    · obtain ⟨h₁,h₂,h₃⟩ := u he hf
      exact projected_signed P r (opp a) b c d n hn (hnz n hn) hp
        (h₁.trans (flip a).symm) (h₂.trans (flip a).symm) (h₃.trans (flip a).symm)
    · obtain ⟨h₁,h₂,h₃⟩ := v he hf
      exact projected_signed P r a (opp b) c d n hn (hnz n hn) hp
        ((flip b).trans (by rw [h₁,neg_neg])) h₂ h₃
    · obtain ⟨h₁,h₂,h₃⟩ := w he hf
      exact projected_signed P r a b (opp c) d n hn (hnz n hn) hp h₁
        ((flip c).trans (by rw [h₂,neg_neg])) h₃
    · obtain ⟨h₁,h₂,h₃⟩ := x he hf
      exact projected_signed P r a b c (opp d) n hn (hnz n hn) hp h₁ h₂
        ((flip d).trans (by rw [h₃,neg_neg]))
    · obtain ⟨h₁,h₂,h₃⟩ := y he hf
      apply projected_signed P r (opp a) (opp b) (opp c) (opp d) n hn (hnz n hn) hp
      · rw [flip,flip,h₁]
      · rw [flip,flip,h₂]
      · rw [flip,flip,h₃]
  simp only [planePoint, ite_eq_right hn]
  classical
  exact direct_nonboundary _ _ _ _ _ _ hab hac had hbc

variable [Fintype ι]
def LandingSum (P : ι → FourBranch K) : Prop :=
  ∀ (r : FourKind) (i j k l : Fin 5), FourWindow r i j k l →
    (∀ n, mult P n ≠ 0 → residue P n l ≠ 0) → ∀ (s t u v : Bool),
    PlaneSum P (i,s) (j,t) (k,u) (l,v) (planePoint P r (i,s) (j,t) (k,u) (l,v))
      (fourExtend K r r.signPoint)

theorem planeSections_of_landing {P : ι → FourBranch K} (hs : LandingSum P) :
    PlaneSections P (RingHom.id K) := by
  intro r i j k l hw hnz
  refine ⟨boundaryPoint P r i j k l,fun n hn =>
    boundaryPoint_projected P r i j k l hw n hn (hnz n hn),?_⟩
  intro s t u v
  exact ⟨_,hs r i j k l hw hnz s t u v,planePoint_eq P r (i,s) (j,t) (k,u) (l,v),
    planePoint_directions P r (i,s) (j,t) (k,u) (l,v) hw hnz⟩

#print axioms planeSections_of_landing
end
end Buchi.S2.FourBranch
