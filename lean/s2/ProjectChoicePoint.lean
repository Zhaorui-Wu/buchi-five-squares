import ProjectChoice

namespace Buchi.S2.ProjectChoice

theorem coefficient_bound {t m : ℕ} (ht : 1 ≤ t) (hu : t ≤ U m) (j : Fin 5) :
    1 ≤ t^j.val ∧ t^j.val ≤ (U m)^4 :=
  ⟨one_le_pow₀ ht, (Nat.pow_le_pow_right ht (Nat.le_of_lt_succ j.isLt)).trans
    (Nat.pow_le_pow_left hu _)⟩

/-- At the physical point every coordinate contributes nonnegatively,
and any one of the five may realize the height H. -/
theorem physical {R : Type} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {H : R} {t : ℕ} (ht : 1 ≤ t) (a : Fin 5 → R)
    (ha : ∀ i, 0 ≤ a i) (hH : ∃ i, H ≤ a i) : H ≤ Z t a := by
  obtain ⟨i,hi⟩ := hH
  have ht' : 1 ≤ (t:R) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [Nat.cast_add, Nat.cast_one]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact hi.trans ((le_mul_of_one_le_left (ha i) (one_le_pow₀ ht')).trans
    (Finset.single_le_sum (f := fun j : Fin 5 => (t:R)^j.val * a j)
      (fun j _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (ha j)) (Finset.mem_univ i)))

variable {k : Type} [Field k]

/-- The first two entries of a nonzero boundary row with squares in
arithmetic progression cannot both vanish. -/
theorem first_two {a : Fin 5 → k} (ha : a ≠ 0)
    (hap : ∃ u v : k, ∀ j, a j ^ 2 = u + (j.val:k)*v) :
    a 0 ≠ 0 ∨ a 1 ≠ 0 := by
  by_contra! h
  obtain ⟨u,v,hp⟩ := hap
  have hu : u = 0 := by simpa [h.1, eq_comm] using hp 0
  have hv : v = 0 := by simpa [h.2, hu, eq_comm] using hp 1
  apply ha
  funext j
  simpa [hu,hv] using hp j

/-- On a single projective Galois orbit, a common chart exists.
The scalar multiplying each conjugate is allowed to vary. -/
theorem orbit_chart {P : Type} [Nonempty P] (a : P → Fin 5 → k)
    (ha : ∀ p, a p ≠ 0)
    (hap : ∀ p, ∃ u v : k, ∀ j, a p j ^ 2 = u + (j.val:k)*v)
    (horbit : ∀ p q, ∃ (σ : k ≃+* k) (c : k), c ≠ 0 ∧
      ∀ j, a q j = c * σ (a p j)) :
    ∃ i : Fin 5, (i = 0 ∨ i = 1) ∧ ∀ p, a p i ≠ 0 := by
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨i,hi,hp⟩ : ∃ i : Fin 5, (i = 0 ∨ i = 1) ∧ a p i ≠ 0 := by
    rcases first_two (ha p) (hap p) with h | h
    · exact ⟨0,Or.inl rfl,h⟩
    · exact ⟨1,Or.inr rfl,h⟩
  refine ⟨i,hi,fun q => ?_⟩
  obtain ⟨σ,c,hc,e⟩ := horbit p q
  rw [e]
  exact mul_ne_zero hc ((map_ne_zero σ).mpr hp)

#print axioms physical
#print axioms orbit_chart
end Buchi.S2.ProjectChoice
