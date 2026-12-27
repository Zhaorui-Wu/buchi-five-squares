import FourPlaneNorm

/-! The four-root cover is unramified at *all* finite points, including
x=0,-c,-e. Take the square roots of the two unit factors first. -/
namespace Buchi.S2.FourKind
noncomputable section
open PowerSeries
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

theorem unit_square {a : K⟦X⟧} (ha : constantCoeff a ≠ 0) :
    ∃ b : K⟦X⟧, b^2 = a := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff a) zero_lt_two
  have hn : b ≠ 0 := fun hz => ha (by rw [← hb,hz]; simp)
  let f : Polynomial K⟦X⟧ := Polynomial.X^2 - Polynomial.C a
  let I : Ideal K⟦X⟧ := Ideal.span {X}
  have hf : f.Monic := Polynomial.monic_X_pow_sub_C a two_ne_zero
  have hx : f.eval (C b) ∈ I := by
    rw [Ideal.mem_span_singleton,X_dvd_iff]
    simp [f,hb]
  have hd : IsUnit (f.derivative.eval (C b)) := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    simp [f,hn]
  obtain ⟨z,hz,_⟩ := HenselianRing.is_henselian f hf (C b) hx (hd.map (Ideal.Quotient.mk I))
  exact ⟨z,by simpa [Polynomial.IsRoot,f,sub_eq_zero] using hz⟩

theorem factor_square {a b y : K⟦X⟧} (he : y^2 = a * b)
    (hc : constantCoeff a = 0 → constantCoeff b ≠ 0) :
    ∃ u : K⟦X⟧, u^2 = a := by
  by_cases hn : constantCoeff a ≠ 0
  · exact unit_square hn
  have hb := hc (not_ne_iff.mp hn)
  obtain ⟨w,hw⟩ := unit_square hb
  have hu : IsUnit w := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    intro hh
    apply hb
    rw [← hw,map_pow,hh]
    simp
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  refine ⟨y*v,?_⟩
  rw [mul_pow,he,← hw,mul_assoc,← mul_pow,hv,one_pow,mul_one]

theorem scaled_square {a : K⟦X⟧} {n : ℕ} (hn : 0 < n)
    (h : ∃ b : K⟦X⟧, b^2 = a) : ∃ u : K⟦X⟧, (n : K⟦X⟧) * u^2 = a := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (n:K)⁻¹ zero_lt_two
  refine ⟨C c*b,?_⟩
  have hu : (n:K⟦X⟧) * C (c^2) = 1 := by
    rw [← map_natCast C,← map_mul,hc,mul_inv_cancel₀ (show (n : K) ≠ 0 by exact_mod_cast hn.ne'),map_one]
  rw [mul_pow,← map_pow,hb,← mul_assoc,hu,one_mul]

theorem series_lift (r : FourKind) {x y : K⟦X⟧}
    (he : y^2 = x*(x+r.c)*(x+r.e)) : ∃ u v w : K⟦X⟧, Lift r u v w x y := by
  have hn : (r.c : K) ≠ 0 ∧ (r.e : K) ≠ 0 ∧ (r.c : K) ≠ r.e := by
    cases r <;> norm_num [c,e]
  obtain ⟨u,hu⟩ := scaled_square r.k_pos
    (factor_square (show y^2 = x*((x+r.c)*(x+r.e)) by rw [he,mul_assoc]) (by
      intro hx
      simp [hx,hn.1,hn.2.1]))
  obtain ⟨v,hv⟩ := scaled_square (show 0 < r.k+r.c from Nat.add_pos_left r.k_pos r.c)
    (factor_square (show y^2 = (x+r.c)*(x*(x+r.e)) by rw [he]; ring) (by
      intro hx
      rw [map_add,map_natCast,add_eq_zero_iff_eq_neg] at hx
      rw [map_mul,map_add,map_natCast,hx]
      exact mul_ne_zero (neg_ne_zero.mpr hn.1)
        (fun h => hn.2.2 (neg_injective (add_eq_zero_iff_eq_neg.mp h)))))
  obtain ⟨w,hw⟩ := scaled_square (show 0 < r.k+r.e from Nat.add_pos_left r.k_pos r.e)
    (factor_square (show y^2 = (x+r.e)*(x*(x+r.c)) by rw [he]; ring) (by
      intro hx
      rw [map_add,map_natCast,add_eq_zero_iff_eq_neg] at hx
      rw [map_mul,map_add,map_natCast,hx]
      exact mul_ne_zero (neg_ne_zero.mpr hn.2.1)
        (fun h => hn.2.2 (neg_injective (add_eq_zero_iff_eq_neg.mp h)).symm)))
  rw [Nat.cast_add] at hv hw
  have hh : y^2 = (r.ell*u*v*w)^2 := by
    rw [he,← hv,← hw,← hu]
    cases r <;> norm_num [k,c,e,ell] <;> ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
  · exact ⟨u,v,w,hu.symm,h,hv,hw⟩
  exact ⟨u,v,-w,hu.symm,by rw [mul_neg,h],hv,by rw [neg_sq,hw]⟩

#print axioms series_lift

end
end Buchi.S2.FourKind
