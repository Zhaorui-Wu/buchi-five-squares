import Mathlib

namespace Buchi.S11

/-- One and the same excluded integer controls the coordinates, the shift
and the entire moment matrix. The final cofactor can include all roots. -/
theorem good_prime (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    {n : ℕ} (x y t r : ℤ) (M : Matrix (Fin n) (Fin n) ℤ)
    (hp : ¬ (p:ℤ) ∣ x*y*t*M.det*r) :
    (x:k) ≠ 0 ∧ (y:k) ≠ 0 ∧ (t:k) ≠ 0 ∧
      (Matrix.of (fun i j => (M i j : k) ^ (p^21))).det ≠ 0 := by
  have h : ((x*y*t*M.det*r : ℤ) : k) ≠ 0 :=
    mt (CharP.intCast_eq_zero_iff k p _).mp hp
  simp only [Int.cast_mul, ne_eq, mul_eq_zero, not_or] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, ?_⟩
  let F := (iterateFrobenius k p 21).comp (Int.castRingHom k)
  have hd : F M.det ≠ 0 := pow_ne_zero (p^21) h.1.2
  rw [F.map_det M] at hd
  exact hd

#print axioms good_prime
end Buchi.S11
