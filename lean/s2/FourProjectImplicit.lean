import FourProjectRatios
import FourProjectTangent

open PowerSeries
namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K]
  {a b c d : Mark} {x y z u v w : K⟦X⟧} {e : ℕ} {t : K}

theorem cubic_subst (hc : cubicForm a b c d x y z = 0)
    {τ : K⟦X⟧} (hτ : τ.constantCoeff = 0) (θ : K⟦X⟧) :
    cubicForm a b c d (θ*x.subst τ) (θ*y.subst τ) (θ*z.subst τ) = 0 := by
  have h := congrArg (substAlgHom (R := K) (HasSubst.of_constantCoeff_zero' hτ)) hc
  simp only [cubicForm,stepR,map_add,map_sub,map_mul,map_pow,map_zero,map_natCast] at h
  simp only [coe_substAlgHom] at h
  unfold cubicForm stepR
  linear_combination θ^3*h

variable [CharZero K]
theorem match_third (hc : cubicForm a b c d x y z = 0)
    (hd : dz (stepR a b : K⟦X⟧).constantCoeff (stepR a c : K⟦X⟧).constantCoeff
      x.constantCoeff y.constantCoeff z.constantCoeff ≠ 0)
    (hw : Van (cubicForm a b c d u v w) e)
    (ht : t ≠ 0) (hz : w.constantCoeff = t*z.constantCoeff)
    {τ θ : K⟦X⟧} (hτ : τ.constantCoeff = 0) (hθ : θ.constantCoeff = t)
    (h₁ : u = θ * x.subst τ) (h₂ : v = θ * y.subst τ) : Van (w - θ*z.subst τ) e := by
  let s : K⟦X⟧ := θ * z.subst τ
  have hs : cubicForm a b c d u v s = 0 := by rw [h₁,h₂]; exact cubic_subst hc hτ θ
  let q := stepR a b*v*(w+s-v) + stepR a c*u*(u-w-s)
  have he : q*(w-s) = cubicForm a b c d u v w := by
    unfold q cubicForm
    unfold cubicForm at hs
    linear_combination -hs
  have hq : q.constantCoeff ≠ 0 := by
    simp only [q,s,h₁,h₂,map_add,map_mul,map_sub,hθ,hz,subst_cc hτ]
    convert mul_ne_zero (pow_ne_zero 2 ht) hd using 1
    unfold dz
    ring
  exact Van.cancel (by rwa [he] : Van (q*(w-s)) e) hq

theorem match_first (hc : cubicForm a b c d x y z = 0)
    (hs : Smooth (stepR a b : K⟦X⟧).constantCoeff (stepR a c : K⟦X⟧).constantCoeff
      (stepR a d : K⟦X⟧).constantCoeff x.constantCoeff y.constantCoeff z.constantCoeff)
    (hw : Van (cubicForm a b c d u v w) e)
    (ht : t ≠ 0)
    (hx : u.constantCoeff = t*x.constantCoeff)
    (hy : v.constantCoeff = t*y.constantCoeff)
    (hz : w.constantCoeff = t*z.constantCoeff)
    (h : x.constantCoeff * coeff 1 y ≠ y.constantCoeff * coeff 1 x) :
    ∃ τ θ : K⟦X⟧, τ.constantCoeff = 0 ∧ θ.constantCoeff = t ∧
      Van (u - θ * x.subst τ) e ∧ Van (v - θ * y.subst τ) e ∧ Van (w - θ * z.subst τ) e := by
  obtain ⟨τ,θ,hτ,hθ,h₁,h₂⟩ := match_two ht hx hy h
  exact ⟨τ,θ,hτ,hθ,by simp [Van,h₁],by simp [Van,h₂],
    match_third hc (dz_of_arc hc hs h) hw ht hz hτ hθ h₁ h₂⟩

#print axioms match_first
end
end Buchi.S2.FourBranch
