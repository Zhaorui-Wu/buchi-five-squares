import FirstRawBox

open MvPolynomial
namespace Buchi.S9
noncomputable section

variable {k K J : Type} [Field k] [Field K] [Algebra k K] [Fintype J]
    (p : ℕ) (Q : J → MvPolynomial (Fin 21) (BoxSlots k 21))
    (N : Option (Fin 21) × J → K)

/-- The initial combination has weight D. The 21 reduction rows gain
    the exact missing z-weight (firstG − 44A)P up to the common side. -/
def firstMixRow (l : Option (Fin 21)) : MvPolynomial (Fin 21) (BoxSlots K 21) :=
  ∑ j, C (C (N (l,j)) * X none ^ (l.elim 0 (fun _ => (firstG - 44 * BuchiS8.A) * p^21))) *
    map (map (algebraMap k K)) (Q j)

theorem firstMixRow_coeff (l : Option (Fin 21)) (b : Fin 21 →₀ ℕ) :
    (firstMixRow p Q N l).coeff b =
      ∑ j, C (N (l,j)) * X none ^ (l.elim 0 (fun _ => (firstG - 44 * BuchiS8.A) * p^21)) *
        map (algebraMap k K) ((Q j).coeff b) := by
  simp only [firstMixRow, coeff_sum, coeff_C_mul, coeff_map]

variable (hq : ∀ j, ∀ b ∈ (Q j).support, ∀ i ∈ ((Q j).coeff b).support,
    Finsupp.weight (hWeight p) i + Finsupp.weight (rawSide p) b = 44 * BuchiS8.A * p^21)

include hq in
theorem firstMixRow_le (l : Option (Fin 21)) (b : Fin 21 →₀ ℕ)
    (hb : b ∈ (firstMixRow p Q N l).support) :
    Finsupp.weight (rawSide p) b ≤ 44 * BuchiS8.A * p^21 := by
  rw [mem_support_iff, firstMixRow_coeff] at hb
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  have hn : (Q j).coeff b ≠ 0 := by
    intro h
    rw [h,map_zero,mul_zero] at hj
    exact hj rfl
  obtain ⟨i,hi⟩ := support_nonempty.mpr hn
  exact (Nat.le_add_left _ _).trans_eq (hq j b (mem_support_iff.mpr hn) i hi)

include hq in
theorem firstMixRow_lt (hp : 0 < p) :
    ∀ i, ∀ b ∈ (firstMixRow p Q N (some i)).support,
      Finsupp.weight (rawSide p) b < rawSide p i * firstRawLength p i := by
  intro i b hb
  rw [firstRaw_side]
  exact (firstMixRow_le p Q N hq _ _ hb).trans_lt
    (Nat.mul_lt_mul_of_pos_right firstG_spec.1 (pow_pos hp 21))

include hq in
theorem firstMixRow_grade :
    ∀ l, ∀ b ∈ (firstMixRow p Q N l).support, ∀ i ∈ ((firstMixRow p Q N l).coeff b).support,
      Finsupp.weight (hWeight p) i + Finsupp.weight (rawSide p) b =
        l.elim (44 * BuchiS8.A * p^21) (fun j => rawSide p j * firstRawLength p j) := by
  intro l b hb i hi
  have hle := firstMixRow_le p Q N hq _ _ hb
  let a := l.elim 0 (fun _ => (firstG - 44 * BuchiS8.A) * p^21)
  have hz : IsWeightedHomogeneous (hWeight p) (X none : BoxSlots K 21) 1 :=
    isWeightedHomogeneous_X K (hWeight p) none
  have hm : IsWeightedHomogeneous (hWeight p) ((firstMixRow p Q N l).coeff b)
      (a + (44 * BuchiS8.A * p^21 - Finsupp.weight (rawSide p) b)) := by
    rw [firstMixRow_coeff]
    apply IsWeightedHomogeneous.sum
    intro j _
    have hZ : IsWeightedHomogeneous (hWeight p)
        (C (N (l,j)) * (X none : BoxSlots K 21) ^ a) a := by
      simpa using (hz.pow a).C_mul (N (l,j))
    apply hZ.mul
    intro e he
    have he' := support_map_subset _ _ (mem_support_iff.mpr he)
    have hb' : b ∈ (Q j).support := mem_support_iff.mpr (support_nonempty.mp ⟨e,he'⟩)
    exact Nat.eq_sub_of_add_eq (hq j b hb' e he')
  rw [hm (mem_support_iff.mp hi), add_assoc, Nat.sub_add_cancel hle]
  cases l with
  | none => exact zero_add _
  | some j =>
    change (firstG - 44 * BuchiS8.A) * p^21 + 44 * BuchiS8.A * p^21 = rawSide p j * firstRawLength p j
    rw [firstRaw_side, ← Nat.add_mul, Nat.sub_add_cancel firstG_spec.1.le]

theorem firstMixRow_low {I : Ideal (BoxSlots K 21)}
    (hl : ∀ j b, Finsupp.weight (rawSide p) b ≤ reserve9 * p^21 →
      map (algebraMap k K) ((Q j).coeff b) ∈ I) :
    ∀ l, ∀ b ∈ (firstMixRow p Q N l).support, Finsupp.weight (rawSide p) b ≤ reserve9 * p^21 →
      (firstMixRow p Q N l).coeff b ∈ I := by
  intro l b _ hb
  rw [firstMixRow_coeff]
  exact Ideal.sum_mem I (fun j _ => I.mul_mem_left _ (hl j b hb))

/-- The mixed rows give the first raw-weight reduction system over K. -/
def firstMixSystem (hp : 0 < p)
    (h : ∀ j, ∀ b ∈ (Q j).support, ∀ i ∈ ((Q j).coeff b).support,
      Finsupp.weight (hWeight p) i + Finsupp.weight (rawSide p) b = 44 * BuchiS8.A * p^21)
    {I : Ideal (BoxSlots K 21)}
    (hl : ∀ j b, Finsupp.weight (rawSide p) b ≤ reserve9 * p^21 →
      map (algebraMap k K) ((Q j).coeff b) ∈ I) :
    Reduction.System (firstRawLength p) (rawSide p) (rawSide p) (hWeight p)
      (reserve9 * p^21) (44 * BuchiS8.A * p^21) I :=
  Reduction.System.shiftBox (firstMixRow p Q N) (firstMixRow_lt p Q N h hp)
    (firstMixRow_grade p Q N h) (firstMixRow_low p Q N hl)

#print axioms firstMixSystem

end
end Buchi.S9
