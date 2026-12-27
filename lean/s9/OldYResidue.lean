import Thicken

open Polynomial
namespace Buchi.S9

/-- §8.4. Choose the y-residue containing the leading term of G. The
single top Hasse extraction keeps that coefficient over the ring k[x]. -/
theorem old_y_residue {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (G : k[X][X]) (hG : G ≠ 0) :
    ∃ j < p^21, ∃ V : k[X][X], V ≠ 0 ∧
      hasseDeriv (p^21-1) (X^(p^21-1-j)*G) = expand (k[X]) (p^21) V := by
  have hp : 0 < p^21 := pow_pos (Fact.out : p.Prime).pos _
  let j := G.natDegree % p^21
  let n := G.natDegree / p^21
  have hj : j < p^21 := Nat.mod_lt _ hp
  have hn : n*p^21 + j = G.natDegree := by
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.mod_add_div _ _
  obtain ⟨V,hV⟩ := residue p 21 (X^(p^21-1-j)*G)
  refine ⟨j,hj,V,?_,hV⟩
  have hu : X ∣ ((X + 1 : k[X][X])^n - C 1) := by
    rw [X_dvd_iff]
    simp [coeff_X_add_one_pow]
  obtain ⟨A,hA⟩ := hu
  have he : V.coeff n = G.coeff G.natDegree := by
    rw [← coeff_expand_mul hp V n, ← hV, hasseDeriv_coeff, ← coeff_X_add_one_pow k[X],
      pow_add, pow_mul, sub_eq_iff_eq_add'.mp hA, frob_coeff p 21 _ _ _ _ (by omega),
      coeff_X_add_one_pow, Nat.choose_self, Nat.cast_one, one_pow, one_mul, one_mul,
      show n*p^21+(p^21-1) = G.natDegree + (p^21-1-j) by omega, coeff_X_pow_mul]
  intro hz
  exact leadingCoeff_ne_zero.mpr hG (he.symm.trans (by rw [hz, coeff_zero]))

#print axioms old_y_residue
end Buchi.S9
