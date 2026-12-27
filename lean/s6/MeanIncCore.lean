import MeanDefs

/-! Inclusion-exclusion for the two groups of coordinates. All sums are
finite throughout; in particular no limiting volume argument is needed. -/

namespace Buchi.S6.Mean
noncomputable section
open Finset Buchi.S6.Tail

def boxSet {α : Type} (D : Finset (α → ℕ)) (S T : Finset α) (u v : ℕ) :=
  D.filter fun a => (∀ i ∈ S, a i ≤ u) ∧ ∀ i ∈ T, a i ≤ v

def boxCount (n u v : ℕ) : ℕ :=
  (boxSet (dots n) front frontᶜ u v).card

def shiftedSet {α : Type} (D : Finset (α → ℕ)) (s t : Finset α) (u v : ℕ) :=
  D.filter fun a => (∀ i ∈ s, u+1 ≤ a i) ∧ ∀ i ∈ t, v+1 ≤ a i

private theorem indicator {α : Type} [DecidableEq α] (s : Finset α) (a : α → ℕ) (u : ℕ) :
    (if ∀ i ∈ s, a i ≤ u then (1:ℝ) else 0) =
      ∑ t ∈ s.powerset, (-1:ℝ)^t.card * (if ∀ i ∈ t, u+1 ≤ a i then 1 else 0) := by
  let f (i : α) : ℝ := if u+1 ≤ a i then 1 else 0
  have hprod : (if ∀ i ∈ s, a i ≤ u then (1:ℝ) else 0) = ∏ i ∈ s, (1 - f i) := by
    split
    · next h =>
      refine (prod_eq_one fun i hi => ?_).symm
      have hu : ¬ u+1 ≤ a i := by have := h i hi; omega
      simp only [f, ite_eq_right hu, sub_zero]
    · next h =>
      push Not at h
      obtain ⟨i, hi, hu⟩ := h
      have hu' : u+1 ≤ a i := hu
      exact (prod_eq_zero hi (by simp only [f, ite_eq_left hu', sub_self])).symm
  rw [hprod, prod_sub (fun _ : α => (1:ℝ)) f]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_const_one, mul_one]
  apply congrArg (fun z : ℝ => (-1)^t.card * z)
  split
  · next h => exact prod_eq_one fun i hi => ite_eq_left (h i hi)
  · next h =>
    push Not at h
    obtain ⟨i, hi, hu⟩ := h
    exact prod_eq_zero hi (ite_eq_right (not_le.mpr hu))

private theorem upper_filter {α : Type} [DecidableEq α]
    (D : Finset (α → ℕ)) (s : Finset α) (u : ℕ) :
    (((D.filter fun a => ∀ i ∈ s, a i ≤ u).card) : ℝ) =
      ∑ t ∈ s.powerset, (-1:ℝ)^t.card * ((D.filter fun a => ∀ i ∈ t, u+1 ≤ a i).card : ℝ) := by
  rw [natCast_card_filter]
  have ht := sum_congr (show D = D from rfl) (fun a _ => indicator s a u)
  rw [ht]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum, sum_boole]

private theorem two_filters {α : Type} [DecidableEq α]
    (D : Finset (α → ℕ)) (S T : Finset α) (u v : ℕ) :
    (((D.filter fun a => (∀ i ∈ S, a i ≤ u) ∧ ∀ i ∈ T, a i ≤ v).card) : ℝ) =
      ∑ s ∈ S.powerset, (-1:ℝ)^s.card * (∑ t ∈ T.powerset, (-1:ℝ)^t.card *
        (D.filter fun a => (∀ i ∈ s, u+1 ≤ a i) ∧ ∀ i ∈ t, v+1 ≤ a i).card) := by
  rw [← filter_filter, filter_comm, upper_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [filter_comm, upper_filter]
  simp only [filter_filter]

theorem box_powersets (n u v : ℕ) :
    (boxCount n u v : ℝ) = ∑ s ∈ front.powerset, (-1:ℝ)^s.card *
      (∑ t ∈ frontᶜ.powerset, (-1:ℝ)^t.card *
        (shiftedSet (dots n) s t u v).card) :=
  two_filters (dots n) front frontᶜ u v

def displacement (s t : Finset (Fin 42)) (u v : ℕ) : Vec := fun i =>
  (if i ∈ s then u+1 else 0) + (if i ∈ t then v+1 else 0)

theorem displacement_sum (s t : Finset (Fin 42)) (u v : ℕ) :
    ∑ i, displacement s t u v i = s.card * (u+1) + t.card * (v+1) := by
  simp [displacement, sum_add_distrib]

theorem displacement_iff {s t : Finset (Fin 42)} (hs : s ⊆ front) (ht : t ⊆ frontᶜ)
    (u v : ℕ) (a : Vec) :
    (∀ i, displacement s t u v i ≤ a i) ↔
      (∀ i ∈ s, u+1 ≤ a i) ∧ ∀ i ∈ t, v+1 ≤ a i := by
  constructor
  · intro h
    constructor
    · intro i hi
      exact le_trans (by simp [displacement, hi]) (h i)
    · intro i hi
      exact le_trans (by simp [displacement, hi]) (h i)
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i ∈ s
    · have hi' : i ∉ t := fun h => mem_compl.mp (ht h) (hs hi)
      simpa [displacement, hi, hi'] using h1 i hi
    by_cases hi' : i ∈ t
    · simpa [displacement, hi, hi'] using h2 i hi'
    simp [displacement, hi, hi']

end
end Buchi.S6.Mean
