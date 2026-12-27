import FlowPulse

open WittVector
namespace Buchi.S7
noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
local notation "W" => WittVector p R

private theorem tail_add (n : ℕ) (x y : W) :
    (x + tail n y).coeff n = x.coeff n + y.coeff n := by
  have ht (z : W) : tail n z = verschiebung^[n] ((tail n z).shift n) := by
    apply eq_iterate_verschiebung
    intro i hi
    simp [tail,select,not_le.mpr hi]
  have hv (u v : W) (k : ℕ) :
      verschiebung^[k] u + verschiebung^[k] v = verschiebung^[k] (u+v) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ← map_add, ih]
  have he (z : W) : (verschiebung^[n] z).coeff n = z.coeff 0 := by
    simpa using iterate_verschiebung_coeff z n 0
  conv_lhs => rw [← init_add_tail x n, add_assoc,ht x,ht y,hv]
  rw [coeff_add_of_disjoint,he,add_coeff_zero]
  · simp [shift_coeff,init,tail,select]
  · intro i
    by_cases hi : i < n
    · exact Or.inr (iterate_verschiebung_coeff_eq_zero _ hi)
    · left
      simp [init,select,hi]

private theorem carry_init (n : ℕ) (x y : W) :
    (x+y).coeff n - x.coeff n - y.coeff n = (init n x + init n y).coeff n := by
  have he : x+y = (init n x + init n y) + tail n x + tail n y := by
    rw [add_right_comm (init n x),init_add_tail, add_assoc,init_add_tail]
  rw [he,tail_add,tail_add]
  abel

omit [Fact p.Prime] in
private theorem head_eq {n : ℕ} {x y : W} (h : ∀ j < n, x.coeff j = y.coeff j) :
    init n x = init n y := by
  ext j
  by_cases hj : j < n
  · simp [init,select,hj,h j hj]
  · simp [init,select,hj]

/-- At each slot the additive carry depends only on strictly lower slots. -/
theorem carry_eq (x y u v : TruncatedWittVector p 22 R) (i : Fin 22)
    (h : ∀ j : Fin 22, j.val < i.val → x.coeff j = u.coeff j)
    (g : ∀ j : Fin 22, j.val < i.val → y.coeff j = v.coeff j) :
    (x+y).coeff i - x.coeff i - y.coeff i =
      (u+v).coeff i - u.coeff i - v.coeff i := by
  obtain ⟨x,rfl⟩ := truncate_surjective (p := p) (n := 22) (R := R) x
  obtain ⟨y,rfl⟩ := truncate_surjective (p := p) (n := 22) (R := R) y
  obtain ⟨u,rfl⟩ := truncate_surjective (p := p) (n := 22) (R := R) u
  obtain ⟨v,rfl⟩ := truncate_surjective (p := p) (n := 22) (R := R) v
  have hx : init i.val x = init i.val u :=
    head_eq fun j hj => h ⟨j,hj.trans i.isLt⟩ hj
  have hy : init i.val y = init i.val v :=
    head_eq fun j hj => g ⟨j,hj.trans i.isLt⟩ hj
  simp only [← map_add, coeff_truncate, carry_init, hx, hy]

#print axioms carry_eq
end
end Buchi.S7
