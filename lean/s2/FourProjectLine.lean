import FourProjectRatios

open PowerSeries
namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K] [CharZero K] {x y z u v w τ θ : K⟦X⟧} {e n : ℕ}

theorem van_compose (ho : Van τ n) (hτ : τ.constantCoeff = 0) (f : K⟦X⟧)
    (hf : f.constantCoeff = 0) : Van (f.subst τ : K⟦X⟧) n := by
  obtain ⟨g,rfl⟩ := X_dvd_iff.mpr hf
  have hs := HasSubst.of_constantCoeff_zero' hτ
  rw [subst_mul hs,subst_X hs]
  exact ho.right _

theorem line_jet (hn : n ≤ e) (ho : Van τ n) (hτ : τ.constantCoeff = 0)
    (hx : Van (u - θ*x.subst τ) e) (hy : Van (v - θ*y.subst τ) e)
    (hz : Van (w - θ*z.subst τ) e)
    (a b c : K) (ha : a*x.constantCoeff+b*y.constantCoeff+c*z.constantCoeff=0) :
    Van (C a*u+C b*v+C c*w) n := by
  have hs := HasSubst.of_constantCoeff_zero' hτ
  have hb := van_compose ho hτ (C a*x+C b*y+C c*z) (by simp only [map_add,map_mul,constantCoeff_C,ha])
  have hc : (C a*x+C b*y+C c*z).subst τ =
      C a*x.subst τ+C b*y.subst τ+C c*z.subst τ := by
    simp only [subst_add hs,subst_mul hs,subst_C]; rfl
  rw [hc] at hb
  have hl := (((hx.left (C a)).add (hy.left (C b))).add (hz.left (C c))).weaken hn
  convert hl.add (hb.left θ) using 1
  ring

#print axioms line_jet
end
end Buchi.S2.FourBranch
