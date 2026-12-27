import FourPlaneNorm
import FourProjectJetDef

/-! Remove the single base factor in the projection from the center.
The first nonconstant coefficients of the divided coordinates already
prove that the resulting arc is nonradial. -/
open PowerSeries
namespace Buchi.S2.FourKind
noncomputable section
variable {K : Type} [Field K] [CharZero K] {r : FourKind} {u v w x y : K⟦X⟧}

omit [CharZero K] in
private theorem centered_quotient (A B : K⟦X⟧) (h : A.constantCoeff = B.constantCoeff) :
    ∃ U : K⟦X⟧, B-A = X*U := X_dvd_iff.mpr (by simp [h])

omit [CharZero K] in
private theorem center_rel (A B D U V : K⟦X⟧) (m : ℕ)
    (hU : B-A = X*U) (hV : D-A = X*V) (he : D^2-A^2 = m*(B^2-A^2)) :
    2*A*(V-(m:K⟦X⟧)*U) = X*((m:K⟦X⟧)*U^2-V^2) := by
  apply mul_left_cancel₀ (X_ne_zero (R := K))
  rw [sub_eq_iff_eq_add.mp hU,sub_eq_iff_eq_add.mp hV] at he
  linear_combination he

private theorem center_leading {A U V : K⟦X⟧} {m : ℕ} (ha : A.constantCoeff ≠ 0)
    (he : 2*A*(V-(m:K⟦X⟧)*U) = X*((m:K⟦X⟧)*U^2-V^2)) :
    V.constantCoeff = m*U.constantCoeff := by
  have h := congrArg constantCoeff he
  simp only [map_sub,map_mul,map_natCast,map_ofNat,constantCoeff_X,zero_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero ha))

private theorem center_tangent {A U V : K⟦X⟧} (m : ℕ) (hm : 1 < m)
    (hu : U.constantCoeff ≠ 0) (hv : V.constantCoeff = m*U.constantCoeff)
    (he : 2*A*(V-(m:K⟦X⟧)*U) = X*((m:K⟦X⟧)*U^2-V^2)) :
    U.constantCoeff * coeff 1 V ≠ V.constantCoeff * coeff 1 U := by
  intro h
  rw [hv,mul_comm (m:K),mul_assoc] at h
  have h' := mul_left_cancel₀ hu h
  have hd := congrArg (coeff 1) he
  have hc : (m : K⟦X⟧) = C (m:K) := by simp
  rw [hc] at hd
  simp [coeff_one_mul,hv,h'] at hd
  have hp : (m:K) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hq : (m:K)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm.ne')
  apply mul_ne_zero (mul_ne_zero hp hq) (pow_ne_zero 2 hu)
  linear_combination hd

omit [CharZero K] in
private lemma center_signsq (s : Bool) (A : K⟦X⟧) : (rootSign s A)^2 = A^2 := by
  cases s <;> simp [rootSign]

omit [CharZero K] in
private lemma center_sign0 (s : Bool) (A : K⟦X⟧)
    (h : coeff 1 (rootSign s A) = 0) : coeff 1 A = 0 := by
  cases s <;> simpa [rootSign] using h

private theorem Lift.progression (h : Lift r u v w x y) :
    w^2-u^2 = r.j*(v^2-u^2) ∧ 1-u^2 = r.last*(v^2-u^2) := by
  have hv := h.hv
  have hw := h.hw
  rw [h.hx] at hv hw
  cases r <;> norm_num [k,c,e,j,last] at hv hw ⊢
  · constructor
    · apply mul_left_cancel₀ (by intro hn; have := congrArg constantCoeff hn; rw [map_ofNat,map_zero] at this; norm_num at this : (6:K⟦X⟧) ≠ 0)
      linear_combination hw - 4*hv
    · linear_combination -hv
  · constructor
    · apply mul_left_cancel₀ (by intro hn; have := congrArg constantCoeff hn; rw [map_ofNat,map_zero] at this; norm_num at this : (12:K⟦X⟧) ≠ 0)
      linear_combination hw - 9*hv
    · linear_combination -hv
  · constructor
    · apply mul_left_cancel₀ (by intro hn; have := congrArg constantCoeff hn; rw [map_ofNat,map_zero] at this; norm_num at this : (12:K⟦X⟧) ≠ 0)
      linear_combination hw - 3*hv
    · apply mul_left_cancel₀ (by intro hn; have := congrArg constantCoeff hn; rw [map_ofNat,map_zero] at this; norm_num at this : (2:K⟦X⟧) ≠ 0)
      linear_combination -hv

theorem Lift.center (h : Lift r u v w x y)
    (ht : coeff 1 x ≠ 0 ∨ coeff 1 y ≠ 0) (a b c d : Bool)
    (hu : (rootSign a u).constantCoeff = rootSign d 1)
    (hv : (rootSign b v).constantCoeff = rootSign d 1)
    (hw : (rootSign c w).constantCoeff = rootSign d 1) :
    ∃ U V W : K⟦X⟧, rootSign b v - rootSign a u = X*U ∧
      rootSign c w - rootSign a u = X*V ∧ rootSign d 1 - rootSign a u = X*W ∧
      U.constantCoeff ≠ 0 ∧ V.constantCoeff = r.j*U.constantCoeff ∧
      W.constantCoeff = r.last*U.constantCoeff ∧ FourBranch.NonRadial U V W := by
  have hd : (rootSign d (1:K⟦X⟧)).constantCoeff = rootSign d 1 := by
    cases d <;> simp [rootSign]
  have ha : (rootSign a u).constantCoeff ≠ 0 := by rw [hu]; cases d <;> simp [rootSign]
  obtain ⟨U,hU⟩ := centered_quotient _ _ (hu.trans hv.symm)
  obtain ⟨V,hV⟩ := centered_quotient _ _ (hu.trans hw.symm)
  obtain ⟨W,hW⟩ := centered_quotient _ _ (hu.trans hd.symm)
  obtain ⟨hj,hl⟩ := h.progression
  have h₁ := center_rel _ _ _ _ _ r.j hU hV (by simp only [center_signsq,hj])
  have h₂ := center_rel _ _ _ _ _ r.last hU hW (by simp only [center_signsq,one_pow,hl])
  have hV₀ := center_leading ha h₁
  have hW₀ := center_leading ha h₂
  have hU₀ : U.constantCoeff ≠ 0 := by
    intro hz
    have hA : coeff 1 (rootSign a u) = 0 := by
      have h' := congrArg (coeff 1) hW
      cases d <;> simpa [rootSign,coeff_one_mul,hW₀,hz] using h'
    have hB : coeff 1 (rootSign b v) = 0 := by
      simpa [coeff_one_mul,hA,hz] using congrArg (coeff 1) hU
    have hD : coeff 1 (rootSign c w) = 0 := by
      simpa [coeff_one_mul,hA,hV₀,hz] using congrArg (coeff 1) hV
    have hu₁ := center_sign0 a u hA
    have hv₁ := center_sign0 b v hB
    have hw₁ := center_sign0 c w hD
    have hc (n : ℕ) : coeff 1 (n : K⟦X⟧) = 0 := by
      rw [show (n : K⟦X⟧) = C (n : K) by simp]
      rw [coeff_C]
      simp
    simp only [h.hx,h.hy,pow_two,coeff_one_mul,hu₁,hv₁,hw₁,hc,zero_mul,zero_add] at ht
    simp at ht
  exact ⟨U,V,W,hU,hV,hW,hU₀,hV₀,hW₀,.inl (center_tangent r.j (by cases r <;> decide) hU₀ hV₀ h₁)⟩

#print axioms Lift.center
end
end Buchi.S2.FourKind
