import FourPlaneNorm

/-! On the four-root chart the ratio of the first to the last
difference determines the square of the first root, except on the
constant progression. Hence one finite exceptional set of ratios can be
avoided simultaneously for all choices of signs. -/

open MvPolynomial
namespace Buchi.S2.FourKind
noncomputable section

def cubicVal {R : Type} [CommRing R] (r : FourKind) (x y z : R) : R :=
  (y*z^2-z*y^2) + r.j*(z*x^2-x*z^2) + r.last*(x*y^2-y*x^2)

variable {K : Type} [Field K] [CharZero K]

private def firstSquare (r : FourKind) (a : K) : K :=
  ((1-r.last*a^2)/(-1+2*r.last*a-r.last*a^2))^2

private theorem firstSquare_eq (r : FourKind) {u v d : K}
    (hd : d^2 = 1) (hu : u^2 ≠ 1) (hv : (r.last:K)*(v^2-u^2) = 1-u^2) :
    u^2 = r.firstSquare ((v-u)/(d-u)) := by
  have hn : d-u ≠ 0 := sub_ne_zero.mpr (fun he => hu (he ▸ hd))
  let a := (v-u)/(d-u)
  have he : v = u+a*(d-u) := by rw [show a*(d-u) = v-u from div_mul_cancel₀ _ hn]; ring
  have h : u*(-1+2*r.last*a-r.last*a^2) = (1-r.last*a^2)*d := by
    rw [he] at hv
    apply mul_left_cancel₀ hn
    linear_combination hv - hd
  have ha : -1+2*r.last*a-r.last*a^2 ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at h
    have hd' : d ≠ 0 := by rintro rfl; norm_num at hd
    have h₁ := (mul_eq_zero.mp h.symm).resolve_right hd'
    have h₂ : (r.last:K)*a = 1 := by linear_combination (hz - h₁)/2
    have h₃ : a = 1 := by linear_combination -h₁ - a*h₂
    rw [h₃,mul_one] at h₂
    cases r <;> norm_num [last] at h₂
  change u^2 = r.firstSquare a
  unfold firstSquare
  rw [(eq_div_iff ha).mpr h,mul_div_right_comm,mul_pow,hd,mul_one]

omit [CharZero K] in
private theorem cubicVal_eq (r : FourKind) {u v w d : K}
    (hd : d^2 = 1) (hv : (r.last:K)*(v^2-u^2) = 1-u^2)
    (hw : w^2-u^2 = (r.j:K)*(v^2-u^2)) :
    r.cubicVal (v-u) (w-u) (d-u) = 0 := by
  unfold cubicVal
  linear_combination ((w-u)-r.j*(v-u))*(hd-hv) + (r.last*(v-u)-(d-u))*hw

omit [CharZero K] in
private theorem sign_sq (a : Bool) (x : K) : (rootSign a x)^2 = x^2 := by
  cases a <;> simp [rootSign]

variable [IsAlgClosed K]

theorem away_of_finite (r : FourKind) (t : K) (a b c d : Bool) (P : Ternary K)
    (s : Set K) (hs : s.Finite)
    (hbad : ∀ x y z : K, z ≠ 0 → aeval ![x,y,z] P = 0 →
      r.cubicVal x (y-t*z) z = 0 → x/z ∈ s) :
    r.Away (onRoots t a b c d P) := by
  obtain ⟨e,he⟩ := ((hs.image r.firstSquare).insert 1).exists_notMem
  have he' : e ≠ 1 := fun h => he (h.symm ▸ Set.mem_insert 1 _)
  let m : K := (1-e)/r.last
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq e (by decide : 0 < 2)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (e+m) (by decide : 0 < 2)
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (e+r.j*m) (by decide : 0 < 2)
  have hm : (r.last:K)*m = 1-e := mul_div_cancel₀ _ (by cases r <;> norm_num [last])
  have havo (U V W D : K) (hU : U^2 = e) (hV : V^2 = e+m)
      (hW : W^2 = e+r.j*m) (hD : D^2 = 1) :
      aeval ![V-U,W-U+t*(D-U),D-U] P ≠ 0 := by
    intro hp
    have hne : U^2 ≠ 1 := hU.trans_ne he'
    have hn : D-U ≠ 0 := sub_ne_zero.mpr (fun h => hne (h ▸ hD))
    have hV' : (r.last:K)*(V^2-U^2) = 1-U^2 := by rw [hV,hU,add_sub_cancel_left,hm]
    have hW' : W^2-U^2 = (r.j:K)*(V^2-U^2) := by rw [hW,hV,hU,add_sub_cancel_left,add_sub_cancel_left]
    have hs' := hbad _ _ _ hn hp (by rw [add_sub_cancel_right]; exact r.cubicVal_eq hD hV' hW')
    exact he (Set.mem_insert_of_mem _ ⟨_,hs',(r.firstSquare_eq hD hne hV').symm.trans hU⟩)
  have havo' (U V W : K) (hU : U^2 = e) (hV : V^2 = e+m) (hW : W^2 = e+r.j*m) :
      aeval ![U,V,W] (onRoots t a b c d P) ≠ 0 := by
    rw [eval_onRoots]
    exact havo _ _ _ _ ((sign_sq a U).trans hU) ((sign_sq b V).trans hV)
      ((sign_sq c W).trans hW) ((sign_sq d 1).trans (one_pow _))
  refine ⟨u,v,w,r.k*u^2,r.ell*u*v*w,⟨rfl,rfl,?_,?_⟩,?_⟩
  · rw [hu,hv]
    cases r <;> norm_num [m,k,FourKind.c,last] <;> ring
  · rw [hu,hw]
    cases r <;> norm_num [m,k,FourKind.e,j,last] <;> ring
  · rw [eval_deckProduct]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (havo' _ _ _ hu hv hw)
      (havo' _ _ _ hu ((neg_sq v).trans hv) ((neg_sq w).trans hw)))
      (havo' _ _ _ ((neg_sq u).trans hu) hv ((neg_sq w).trans hw)))
      (havo' _ _ _ ((neg_sq u).trans hu) ((neg_sq v).trans hv) hw)

#print axioms away_of_finite
end
end Buchi.S2.FourKind
