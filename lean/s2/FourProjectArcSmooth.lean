import FourProjectSmooth

open PowerSeries
namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K] [CharZero K]

theorem arc_smooth (a b c d : Mark)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1)
    {x y z : K⟦X⟧} (hr : NonRadial x y z) :
    Smooth (stepR a b : K⟦X⟧).constantCoeff (stepR a c : K⟦X⟧).constantCoeff
      (stepR a d : K⟦X⟧).constantCoeff x.constantCoeff y.constantCoeff z.constantCoeff := by
  have hn (i : Mark) (hi : a.1 ≠ i.1) : (stepR a i : K⟦X⟧).constantCoeff ≠ 0 := by
    rw [stepR,map_sub,map_natCast,map_natCast]
    exact sub_ne_zero.mpr fun h => hi (Fin.ext (Nat.cast_injective h.symm))
  have hd (i j : Mark) (hij : i.1 ≠ j.1) :
      (stepR a i : K⟦X⟧).constantCoeff ≠ (stepR a j : K⟦X⟧).constantCoeff := by
    simp only [stepR,map_sub,map_natCast]
    exact fun h => hij (Fin.ext (Nat.cast_injective (sub_left_inj.mp h)))
  apply smooth_of_ne (hn b hab) (hn c hac) (hn d had) (hd b c hbc) (hd b d hbd) (hd c d hcd)
  by_contra! hh
  simp [NonRadial,hh.1,hh.2.1,hh.2.2] at hr

#print axioms arc_smooth
end
end Buchi.S2.FourBranch
