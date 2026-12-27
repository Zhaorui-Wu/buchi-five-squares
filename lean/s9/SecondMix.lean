import SecondFlatten
import BoxToJets
import ShiftBox

open MvPolynomial
namespace Buchi.S9
noncomputable section

variable {k K J : Type} [Field k] [Field K] [Algebra k K] [Fintype J]
    (p : ℕ) (Q : J → MvPolynomial (Fin 21) (SecondSlots k))
    (N : Option (Fin 21) × J → K)

/-- The initial combination has weight D. The 21 reduction rows gain
    one power z^P so that their weight is the side weight D+P. -/
def mixRow (l : Option (Fin 21)) : MvPolynomial (Fin 21) (SecondSlots K) :=
  ∑ j, C (C (N (l,j)) * X none ^ (l.elim 0 (fun _ => p^21))) *
    map (map (algebraMap k K)) (Q j)

theorem mixRow_coeff (l : Option (Fin 21)) (b : Fin 21 →₀ ℕ) :
    (mixRow p Q N l).coeff b =
      ∑ j, C (N (l,j)) * X none ^ (l.elim 0 (fun _ => p^21)) *
        map (algebraMap k K) ((Q j).coeff b) := by
  simp only [mixRow, coeff_sum, coeff_C_mul, coeff_map]

variable (hq : ∀ j, ∀ b ∈ (Q j).support, ∀ i ∈ ((Q j).coeff b).support,
    Finsupp.weight (secondWeight p) i + Finsupp.weight (rawSide p) b = secondE * p^21)

include hq in
theorem mixRow_le (l : Option (Fin 21)) (b : Fin 21 →₀ ℕ)
    (hb : b ∈ (mixRow p Q N l).support) :
    Finsupp.weight (rawSide p) b ≤ secondE * p^21 := by
  rw [mem_support_iff, mixRow_coeff] at hb
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  have hn : (Q j).coeff b ≠ 0 := by
    intro h
    rw [h,map_zero,mul_zero] at hj
    exact hj rfl
  obtain ⟨i,hi⟩ := support_nonempty.mpr hn
  exact (Nat.le_add_left _ _).trans_eq (hq j b (mem_support_iff.mpr hn) i hi)

include hq in
theorem mixRow_lt (hp : 0 < p) :
    ∀ i, ∀ b ∈ (mixRow p Q N (some i)).support,
      Finsupp.weight (rawSide p) b < rawSide p i * secondLength p i := by
  intro i b hb
  rw [secondLength, second_side (rawSide_dvd p i), Nat.add_mul, one_mul]
  exact (mixRow_le p Q N hq _ _ hb).trans_lt (Nat.lt_add_of_pos_right (pow_pos hp 21))

include hq in
theorem mixRow_grade :
    ∀ l, ∀ b ∈ (mixRow p Q N l).support, ∀ i ∈ ((mixRow p Q N l).coeff b).support,
      Finsupp.weight (secondWeight p) i + Finsupp.weight (rawSide p) b =
        l.elim (secondE * p^21) (fun j => rawSide p j * secondLength p j) := by
  intro l b hb i hi
  have hle := mixRow_le p Q N hq _ _ hb
  let a := l.elim 0 (fun _ => p^21)
  have hz : IsWeightedHomogeneous (secondWeight p) (X none : SecondSlots K) 1 :=
    isWeightedHomogeneous_X K (secondWeight p) none
  have hm : IsWeightedHomogeneous (secondWeight p) ((mixRow p Q N l).coeff b)
      (a + (secondE * p^21 - Finsupp.weight (rawSide p) b)) := by
    rw [mixRow_coeff]
    apply IsWeightedHomogeneous.sum
    intro j _
    have hZ : IsWeightedHomogeneous (secondWeight p)
        (C (N (l,j)) * (X none : SecondSlots K) ^ a) a := by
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
    change p^21 + secondE * p^21 = rawSide p j * secondLength p j
    rw [secondLength, second_side (rawSide_dvd p j), Nat.add_mul, one_mul, add_comm]

theorem mixRow_low {I : Ideal (SecondSlots K)}
    (hl : ∀ j b, Finsupp.weight (rawSide p) b ≤ p^21 →
      map (algebraMap k K) ((Q j).coeff b) ∈ I) :
    ∀ l, ∀ b ∈ (mixRow p Q N l).support, Finsupp.weight (rawSide p) b ≤ p^21 →
      (mixRow p Q N l).coeff b ∈ I := by
  intro l b _ hb
  rw [mixRow_coeff]
  exact Ideal.sum_mem I (fun j _ => I.mul_mem_left _ (hl j b hb))

/-- The mixed rows give the actual second reduction system over K. -/
def mixSystem (hp : 0 < p)
    (h : ∀ j, ∀ b ∈ (Q j).support, ∀ i ∈ ((Q j).coeff b).support,
      Finsupp.weight (secondWeight p) i + Finsupp.weight (rawSide p) b = secondE * p^21)
    {I : Ideal (SecondSlots K)}
    (hl : ∀ j b, Finsupp.weight (rawSide p) b ≤ p^21 →
      map (algebraMap k K) ((Q j).coeff b) ∈ I) :
    Reduction.System (secondLength p) (rawSide p) (rawSide p) (secondWeight p)
      (p^21) (secondE*p^21) I :=
  Reduction.System.shiftBox (mixRow p Q N) (mixRow_lt p Q N h hp)
    (mixRow_grade p Q N h) (mixRow_low p Q N hl)

#print axioms mixSystem

end
end Buchi.S9
