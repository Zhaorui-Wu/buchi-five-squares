import FourProjectJetDef
import Mathlib.RingTheory.PowerSeries.Inverse

open PowerSeries
namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K] {x y u v : K⟦X⟧} {t : K}

theorem subst_cc {τ : K⟦X⟧} (h : τ.constantCoeff = 0) (f : K⟦X⟧) :
    constantCoeff (f.subst τ) = f.constantCoeff :=
  constantCoeff_subst_of_constantCoeff_zero (S := K) h f

private theorem invert_arc (f g : K⟦X⟧) (hc : f.constantCoeff = g.constantCoeff)
    (hd : coeff 1 f ≠ 0) : ∃ τ : K⟦X⟧, τ.constantCoeff = 0 ∧ f.subst τ = g := by
  let P := f - C f.constantCoeff
  let Q := g - C f.constantCoeff
  have hP : P.constantCoeff = 0 := by simp [P]
  have hQ : Q.constantCoeff = 0 := by simp [Q, hc]
  have hu : IsUnit (coeff 1 P) := isUnit_iff_ne_zero.mpr (by simpa [P] using hd)
  let S := P.substInvOfIsUnit hu
  have hs : S.constantCoeff = 0 := constantCoeff_substInvOfIsUnit P hu
  have hq' := HasSubst.of_constantCoeff_zero' hQ
  have ht : (S.subst Q).constantCoeff = 0 := (subst_cc hQ S).trans hs
  refine ⟨S.subst Q,ht,?_⟩
  have he : P.subst (S.subst Q) = Q := by
    rw [← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hs) hq' P,
      show P.subst S = X from P.subst_substInvOfIsUnit_right hP hu, subst_X hq']
  have ha : f.subst (S.subst Q) - C f.constantCoeff = g - C f.constantCoeff := by
    unfold P at he
    rw [subst_sub (HasSubst.of_constantCoeff_zero' ht),subst_C] at he
    exact he
  exact sub_left_inj.mp ha

private theorem match_ratio (hx : x.constantCoeff ≠ 0) (ht : t ≠ 0)
    (hu : u.constantCoeff = t*x.constantCoeff) (hv : v.constantCoeff = t*y.constantCoeff)
    (h : x.constantCoeff * coeff 1 y ≠ y.constantCoeff * coeff 1 x) :
    ∃ τ θ : K⟦X⟧, τ.constantCoeff = 0 ∧ θ.constantCoeff = t ∧
      u = θ * x.subst τ ∧ v = θ * y.subst τ := by
  let f := x⁻¹*y
  let g := u⁻¹*v
  have hxu : u.constantCoeff ≠ 0 := hu.symm ▸ mul_ne_zero ht hx
  have hf : x*f=y := by rw [show x*f = x*(x⁻¹*y) from rfl,← mul_assoc,x.mul_inv_cancel hx,one_mul]
  have hg : u*g=v := by rw [show u*g = u*(u⁻¹*v) from rfl,← mul_assoc,u.mul_inv_cancel hxu,one_mul]
  have hc : f.constantCoeff = g.constantCoeff := by
    simp only [f,g,map_mul,constantCoeff_inv,hu,hv]
    field_simp
  have hd : coeff 1 f ≠ 0 := by
    intro he
    apply h
    rw [← hf,coeff_one_mul, map_mul constantCoeff x f,he]
    ring
  obtain ⟨τ,hτ,hs⟩ := invert_arc f g hc hd
  let θ := u*(x.subst τ)⁻¹
  have hθ : θ.constantCoeff = t := by
    simp only [θ,map_mul,constantCoeff_inv,subst_cc hτ,hu]
    exact mul_inv_cancel_right₀ hx t
  have h₁ : u = θ * x.subst τ := by
    unfold θ
    rw [mul_assoc,mul_comm _ (x.subst τ),PowerSeries.mul_inv_cancel _ (by rwa [subst_cc hτ]),mul_one]
  refine ⟨τ,θ,hτ,hθ,h₁,?_⟩
  rw [← hf,subst_mul (HasSubst.of_constantCoeff_zero' hτ),← mul_assoc,← h₁,hs,hg]

theorem match_two (ht : t ≠ 0)
    (hu : u.constantCoeff = t*x.constantCoeff) (hv : v.constantCoeff = t*y.constantCoeff)
    (h : x.constantCoeff * coeff 1 y ≠ y.constantCoeff * coeff 1 x) :
    ∃ τ θ : K⟦X⟧, τ.constantCoeff = 0 ∧ θ.constantCoeff = t ∧
      u = θ * x.subst τ ∧ v = θ * y.subst τ := by
  by_cases hx : x.constantCoeff ≠ 0
  · exact match_ratio hx ht hu hv h
  have hy : y.constantCoeff ≠ 0 := by
    intro he
    apply h
    simp [not_ne_iff.mp hx,he]
  obtain ⟨τ,θ,hτ,hθ,hv',hu'⟩ := match_ratio hy ht hv hu h.symm
  exact ⟨τ,θ,hτ,hθ,hu',hv'⟩

#print axioms match_two
end
end Buchi.S2.FourBranch
