import PlaneFrame

open MvPolynomial
namespace Buchi.S4
noncomputable section
local notation "Poly" => MvPolynomial (Fin 2) ℤ

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (hv : ∀ c : ℤ, c ≠ 0 → v (c:K) = 1)

private theorem frame_pair_degree {F : Poly} {d : Fin 2 →₀ ℕ} (hd : d ∈ F.support) :
    d 0 + d 1 ≤ F.totalDegree := by
  have h := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (by intros; rfl),Fin.sum_univ_two] at h
  exact h

include hv in
/-- If the first partial degree is full, the second coordinate dominates
the poles of the first at every place trivial on the constants. -/
theorem plane_pole_bound (F : Poly) (hf : F ≠ 0) (htop : F.degreeOf 0 = F.totalDegree)
    (x ξ : K) (he : aeval ![x,ξ] F = 0) : v x ≤ max (v ξ) 1 := by
  by_contra! h
  have hx : 0 < v x := zero_lt_one.trans ((le_max_right _ _).trans_lt h)
  obtain ⟨d,hd,hd'⟩ := Finset.exists_mem_eq_sup F.support (support_nonempty.mpr hf)
    (fun d => d 0)
  have hd₀ : d 0 = F.totalDegree := hd'.symm.trans ((degreeOf_eq_sup 0 F).symm.trans htop)
  have hd₁ : d 1 = 0 := by have := frame_pair_degree hd; omega
  let f := fun c => aeval ![x,ξ] (monomial c (F.coeff c))
  have hf' : ∑ c ∈ F.support, f c = 0 := by
    unfold f
    rw [← map_sum,← F.as_sum]
    exact he
  have hval (c : Fin 2 →₀ ℕ) (hc : c ∈ F.support) : v (f c) = v x ^ c 0 * v ξ ^ c 1 := by
    unfold f
    rw [aeval_monomial,Finsupp.prod_pow,Fin.prod_univ_two]
    change v ((F.coeff c:K) * (x ^ c 0 * ξ ^ c 1)) = _
    rw [map_mul,hv _ (mem_support_iff.mp hc),one_mul,map_mul,map_pow,map_pow]
  have hval' : v (f d) = v x ^ F.totalDegree := by
    rw [hval d hd,hd₀,hd₁,pow_zero,mul_one]
  have hlarge : v (∑ c ∈ F.support, f c) = v (f d) := by
    apply v.map_sum_eq_of_lt hd
    intro c hc
    obtain ⟨hc,hne⟩ := Finset.mem_sdiff.mp hc
    have htotal := frame_pair_degree hc
    have hc₀ : c 0 < F.totalDegree := by
      by_contra! heq
      apply hne
      apply Finset.mem_singleton.mpr
      ext i
      fin_cases i
      · exact (show c 0 = d 0 by omega)
      · exact (show c 1 = d 1 by omega)
    rw [hval c hc,hval']
    have hle : v ξ ^ c 1 ≤ max (v ξ) 1 ^ (F.totalDegree - c 0) :=
      (pow_le_pow_left₀ zero_le (le_max_left _ _) _).trans
        (pow_le_pow_right₀ (le_max_right _ _) (by omega))
    have hlt := hle.trans_lt (pow_lt_pow_left₀ h zero_le (Nat.sub_pos_of_lt hc₀).ne')
    have hm := mul_lt_mul_of_pos_left hlt (pow_pos hx (c 0))
    rwa [← pow_add,Nat.add_sub_of_le hc₀.le] at hm
  rw [hf',map_zero,hval'] at hlarge
  exact (pow_pos hx _).ne hlarge

theorem planeFrame_ne_zero (t : ℕ) (F : Poly) (hf : F ≠ 0) : planeFrame t F ≠ 0 := by
  let g : Fin 2 → Poly := ![X 0,X 1 + (t:Poly)*X 0]
  have he : (fun i => bind₁ g (![X 0,X 1 - (t:Poly)*X 0] i)) = X := by
    funext i
    fin_cases i <;> simp [g]
  intro h
  have h' := congrArg (bind₁ g) h
  rw [planeFrame,bind₁_bind₁,he,bind₁_X_left,AlgHom.id_apply,map_zero] at h'
  exact hf h'

include hv in
/-- Every place where either original affine coordinate has a pole
is a pole of ξ=z+t*x, of at least the same order. -/
theorem planeFrame_pole (t : ℕ) (F : Poly) (hf : F ≠ 0)
    (htop : (planeFrame t F).degreeOf 0 = (planeFrame t F).totalDegree)
    (x z : K) (he : aeval ![x,z] F = 0) :
    max (v x) (v z) ≤ max (v (z+(t:K)*x)) 1 := by
  have hx := plane_pole_bound v hv _ (planeFrame_ne_zero t F hf) htop x (z+(t:K)*x)
    ((planeFrame_aeval t F x z).trans he)
  refine max_le hx ?_
  have ht : v (t:K) ≤ 1 := by
    by_cases h : t = 0
    · simp [h]
    · simpa using (hv t (by exact_mod_cast h)).le
  have htx : v ((t:K)*x) ≤ v x := by
    rw [map_mul]
    exact mul_le_of_le_one_left zero_le ht
  have hh := v.map_sub_le (le_max_left (v (z+(t:K)*x)) 1) (htx.trans hx)
  rwa [add_sub_cancel_right] at hh

#print axioms planeFrame_pole
end
end Buchi.S4
