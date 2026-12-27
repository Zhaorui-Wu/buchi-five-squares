import FourProjectJetDef

open PowerSeries
namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K] [CharZero K]
  {a b c d : Mark} {x y z : K⟦X⟧}

omit [CharZero K] in
private theorem det_tangent (A B C x y z u v w : K)
    (h : A*x + B*y + C*z = 0) (h' : A*u + B*v + C*w = 0)
    (hn : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) (hw : x*v ≠ y*u) : C ≠ 0 := by
  intro he
  rw [he,zero_mul,add_zero] at h h'
  have ha : A = 0 := (mul_eq_zero.mp (show (x*v-y*u)*A = 0 by
    linear_combination v*h-y*h')).resolve_left (sub_ne_zero.mpr hw)
  have hb : B = 0 := (mul_eq_zero.mp (show (x*v-y*u)*B = 0 by
    linear_combination x*h'-u*h)).resolve_left (sub_ne_zero.mpr hw)
  exact hn.elim (· ha) fun hbc => hbc.elim (· hb) (· he)

theorem dz_of_arc
    (hf : cubicForm a b c d x y z = 0)
    (hs : Smooth (stepR a b : K⟦X⟧).constantCoeff (stepR a c : K⟦X⟧).constantCoeff
      (stepR a d : K⟦X⟧).constantCoeff x.constantCoeff y.constantCoeff z.constantCoeff)
    (hw : x.constantCoeff * coeff 1 y ≠ y.constantCoeff * coeff 1 x) :
    dz (stepR a b : K⟦X⟧).constantCoeff (stepR a c : K⟦X⟧).constantCoeff
      x.constantCoeff y.constantCoeff z.constantCoeff ≠ 0 := by
  apply det_tangent _ _ _ _ _ z.constantCoeff _ _ (coeff 1 z) _ _ hs hw
  · have ha := congrArg constantCoeff hf
    simp only [cubicForm,map_add,map_mul,map_sub,map_pow,map_zero] at ha
    unfold dz
    linear_combination 3*ha
  · have hb := congrArg (coeff 1) hf
    have he (s : Mark) : coeff 1 (stepR a s : K⟦X⟧) = 0 := by
      unfold stepR
      rw [← map_natCast (C : K →+* K⟦X⟧),← map_natCast (C : K →+* K⟦X⟧) a.1.val]
      simp only [map_sub,coeff_C,one_ne_zero,ite_false,sub_zero]
    simp only [cubicForm,map_add,map_sub,map_zero,coeff_one_mul,coeff_one_pow,he,
      map_mul,map_pow,Nat.cast_ofNat,Nat.reduceSub,pow_one] at hb
    unfold dz
    linear_combination hb

#print axioms dz_of_arc
end
end Buchi.S2.FourBranch
