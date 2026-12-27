import MomentCombineSize
import MomentGrid
import MomentReduce

namespace Buchi.S5

/-- Choose a single small moment vector with nonsingular Hankel matrix,
then reduce its multiplier without changing the vector. -/
theorem moment_combine (D : ℕ) (t y : ℤ) (c h : ℝ)
    (W : Fin (2*D+1) → Fin (2*D+1) → ℤ)
    (ht : 0 < t) (hW : (Matrix.of W).det ≠ 0)
    (hrep : ∀ r, ∃ (u : ℤ) (w : Fin (2*D+1) → ℤ), ∀ j : Fin (2*D+1),
      W r j = u*y^j.val + t*w j)
    (hsize : ∀ r j, |(W r j : ℝ)| ≤ ((2*D+1 : ℕ):ℝ)^(2*D+1) * t * Real.exp (-4*c*h))
    (hmargin : ((2*D+1 : ℕ):ℝ)^(2*D+2) * (D+1 : ℝ) < Real.exp (2*c*h)) :
    ∃ (u : ℤ) (v w : ℕ → ℤ), 0 ≤ u ∧ u < t ∧
      (Matrix.of (fun i j : Fin (D+1) => v (i.val+j.val))).det ≠ 0 ∧
      ∀ j ≤ 2*D, v j = u*y^j + t*w j ∧ |(v j : ℝ)| ≤ t*Real.exp (-2*c*h) ∧
        |w j| ≤ 1+|y|^j := by
  choose u w hu using hrep
  obtain ⟨b,hb,hdet⟩ := moment_grid D W hW
  let idx : ℕ → Fin (2*D+1) := fun j => ⟨j % (2*D+1), Nat.mod_lt _ (by omega)⟩
  have hi (j : ℕ) (hj : j ≤ 2*D) : (idx j).val = j := Nat.mod_eq_of_lt (by omega)
  let v (j : ℕ) : ℤ := ∑ r, (b r : ℤ) * W r (idx j)
  let U : ℤ := ∑ r, (b r : ℤ) * u r
  let q (j : ℕ) : ℤ := ∑ r, (b r : ℤ) * w r (idx j)
  have eq (j : ℕ) (hj : j ≤ 2*D) : v j = U*y^j + t*q j := by
    unfold v U q
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [hu, hi j hj]
    ring
  have bd (j : ℕ) : |(v j : ℝ)| ≤ t*Real.exp (-2*c*h) ∧
      (t:ℝ)*Real.exp (-2*c*h) ≤ t :=
    moment_size D t c h b (fun r => W r (idx j)) ht hb (fun r => hsize r (idx j)) hmargin
  have bv (j : ℕ) (_ : j ≤ 2*D) : ((v j).natAbs : ℤ) ≤ t := by
    rw [Int.natCast_natAbs]
    exact_mod_cast (bd j).1.trans (bd j).2
  obtain ⟨u',hu₀,hu₁,w',hw⟩ := moment_reduce D t U y v q ht eq bv
  refine ⟨u',v,w',hu₀,hu₁,?_,?_⟩
  · have he (i j : Fin (D+1)) : idx (i.val+j.val) = momentIndex i j :=
      Fin.ext (hi _ (by omega))
    simpa only [v, he] using hdet
  · intro j hj
    refine ⟨(hw j hj).1,(bd j).1,?_⟩
    have ha := Nat.cast_le (α := ℤ) |>.mpr (hw j hj).2
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Int.natCast_natAbs] using ha

#print axioms moment_combine
end Buchi.S5
