import RungeAux
import RungeLarge
import RungeSplit

open MvPolynomial Buchi.S3.Param Buchi.S4 Buchi.S4.Window
namespace Buchi.S2

/-- At the height in the paper a second orbit of slopes would give a
small integral auxiliary vanishing at the same point but not containing
the curve. Elimination would then bound the second coordinate strictly
below that height. No analytic expansions are needed for this step. -/
theorem runge_slopes : RungeSlopes := by
  intro F x z N hN hi hp hd hc hf hx hz u v w r hv hr h₁ h₂
  by_contra h
  have hn := runge_top_ne hp
  obtain ⟨G,H,g,k,hg0,hk0,ht,hg,hk,he,hrel⟩ :=
    runge_split hn (homogeneousComponent_isHomogeneous _ _) hv hr h₁ h₂ h
  have hn' : G * H ≠ 0 := ht ▸ hn
  have hg' := runge_mass hp hd hc G (by rw [ht]; exact dvd_mul_right G H)
  have hk' := runge_mass hp hd hc H (by rw [ht]; exact dvd_mul_left H G)
  have hl := (Singular.source_mass F B _ hd hc).1
  have hb : 100 ≤ B := by decide +kernel
  have hz' := runge_size hN hz
  have hpz : 0 < z := by exact_mod_cast (Real.exp_pos _).trans hz'
  rcases runge_large hb hl hg hk hg0 hk0
    ((Nat.le_add_right g k).trans (he.le.trans hd))
    ((Nat.le_add_left k g).trans (he.le.trans hd))
    (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn') hrel hg' hk' hx hpz with hG|hH
  · exact runge_no_big hl hi hp hd hc (ht.trans (mul_comm _ _)) hk hg hk0 hg0
      ((Nat.add_comm _ _).trans he) hf hx hz' hG
  · exact runge_no_big hl hi hp hd hc ht hg hk hg0 hk0 he hf hx hz' hH

#print axioms runge_slopes
end Buchi.S2
