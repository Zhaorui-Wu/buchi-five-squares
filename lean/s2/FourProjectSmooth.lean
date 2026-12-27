import FourProjectJetDef

/-! Smoothness of the binary-minor cubic.  Its three partials are linear
in the three differences A,B,C.  Eliminating B and C factors the determinant
into the six lines along which two of the four coordinates 0,x,y,z coincide. -/
namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K] [CharZero K]

private lemma pair_zero {a u v : K} (ha : a ≠ 0)
    (hu : a*u*(2*v-u) = 0) (hv : a*v*(v-2*u) = 0) : u = 0 ∧ v = 0 := by
  simp only [mul_eq_zero,ha,false_or] at hu hv
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact ⟨hu,hv⟩
  · exact ⟨hu,by linear_combination hv + 2*hu⟩
  · exact ⟨by linear_combination 2*hv - hu,hv⟩
  · exact ⟨by linear_combination (hu - 2*hv)/3, by linear_combination (2*hu - hv)/3⟩

private lemma zero_axis {A B C y z : K} (ha : A ≠ 0)
    (hy : dz C A z 0 y = 0) (hz : dz A B 0 y z = 0) : y = 0 ∧ z = 0 := by
  exact pair_zero ha (by simpa [dz] using hz) (by simpa [dz] using hy)

private lemma zero_diagonal {A B C x z : K} (hab : A ≠ B)
    (hx : dz B C x z x = 0) (hy : dz C A z x x = 0) (hz : dz A B x x z = 0) :
    x = 0 ∧ z = 0 := by
  unfold dz at *
  apply pair_zero (sub_ne_zero.mpr hab)
  · linear_combination hz
  · linear_combination hx + hy

/-- The projective cubic has no singular directions.  The gradient
is nonzero even without assuming that the direction lies on the cubic. -/
theorem smooth_of_ne {A B C x y z : K} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : Smooth A B C x y z := by
  unfold Smooth
  by_contra! hh
  obtain ⟨hx,hy,hz⟩ := hh
  have h : -6*A*x*y*z*(x-y)*(y-z)*(z-x) = 0 := by
    unfold dz at hx hy hz
    linear_combination
      -(x*(x-2*z))*(x*(2*y-x))*hx +
      (y*(y-2*x))*(x*(x-2*z))*hy +
      (z*(2*x-z))*(x*(2*y-x))*hz
  simp only [mul_eq_zero,neg_eq_zero,sub_eq_zero,ha,show (6:K) ≠ 0 by norm_num,false_or] at h
  rcases h with (((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)
  · obtain ⟨rfl,rfl⟩ := zero_axis ha hy hz
    simp at hxyz
  · obtain ⟨rfl,rfl⟩ := zero_axis hb hz hx
    simp at hxyz
  · obtain ⟨rfl,rfl⟩ := zero_axis hc hx hy
    simp at hxyz
  · obtain ⟨rfl,rfl⟩ := zero_diagonal hab hx hy hz
    simp at hxyz
  · obtain ⟨rfl,rfl⟩ := zero_diagonal hbc hy hz hx
    simp at hxyz
  · obtain ⟨rfl,rfl⟩ := zero_diagonal hac.symm hz hx hy
    simp at hxyz

#print axioms smooth_of_ne
end
end Buchi.S2.FourBranch
