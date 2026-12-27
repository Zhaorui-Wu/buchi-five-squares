import ProjectChoiceRoots

namespace Buchi.S2.ProjectChoice
noncomputable section
open Finset

def U (m : ℕ) := 8*(8*m)^2 + 10

theorem budget {d m : ℕ} (hd : d ≤ 8*m) :
    4 * (2 * d.choose 2 + d) < U m := by
  have h : 2*d.choose 2 + d ≤ d^2 := by
    rw [Nat.choose_two_right]
    cases d with
    | zero => decide
    | succ d =>
      rw [Nat.succ_sub_one]
      nlinarith [Nat.div_mul_le_self ((d+1)*d) 2]
  have := Nat.pow_le_pow_left hd 2
  unfold U
  omega

variable {k L I P : Type} [Field k] [CharZero k] [Field L] [CharZero L]
  [Fintype I] [Fintype P]

theorem union_bad {ι : Type} (M : ℕ) (s : Finset ι) (a : ι → Fin 5 → k) :
    (s.biUnion fun i => bad M (a i)).card ≤ s.card * 4 := by
  refine card_biUnion_le.trans ?_
  exact (sum_le_sum (fun i _ => bad_card M (a i))).trans_eq
    (by rw [sum_const, smul_eq_mul])

/-- Only one orientation of a pair has to be tested. Equal rows impose
no condition, e.g. two boundary branches over the same image. -/
theorem pair_exceptions (M : ℕ) (a : I → Fin 5 → k) :
    ∃ s : Finset ℕ, s.card ≤ (Fintype.card I).choose 2 * 4 ∧
      ∀ t ∈ Icc 1 M, t ∉ s → ∀ p q, Z t (a p) = Z t (a q) → a p = a q := by
  let e := (Fintype.equivFin I).symm
  let r := (univ : Finset (Fin (Fintype.card I)))
  let pairs := (r ×ˢ r).filter fun w => w.1 < w.2
  let b := fun w : Fin (Fintype.card I) × Fin (Fintype.card I) => a (e w.1) - a (e w.2)
  refine ⟨pairs.biUnion fun w => bad M (b w), ?_, ?_⟩
  · have hc : pairs.card = (Fintype.card I).choose 2 := by
      rw [show pairs = (r ×ˢ r).filter (fun w => w.1 < w.2) from rfl,
        card_product_filter_lt, show r.card = Fintype.card I by simp [r]]
    exact (union_bad M pairs b).trans_eq (by rw [hc])
  intro t ht hbad p q he
  have sep (i j : Fin (Fintype.card I)) (hij : i < j)
      (h : Z t (a (e i)) = Z t (a (e j))) : a (e i) = a (e j) := by
    by_contra hne
    apply hbad
    refine mem_biUnion.mpr ⟨(i,j), mem_filter.mpr ⟨by simp [r],hij⟩, ?_⟩
    exact mem_bad.mpr ⟨ht, sub_ne_zero.mpr hne, (Z_sub _ _ _).trans (sub_eq_zero.mpr h)⟩
  obtain ⟨i,rfl⟩ := e.surjective p
  obtain ⟨j,rfl⟩ := e.surjective q
  rcases lt_trichotomy i j with h | h | h
  · exact sep i j h he
  · rw [h]
  · exact (sep j i h he.symm).symm

/-- Simultaneously avoid exceptional embedding pairs, boundary pairs and
leading vectors. The two coefficient fields need not be the same. -/
theorem exceptions (M : ℕ) {d : ℕ} (he : Fintype.card I ≤ d) (hp : Fintype.card P ≤ d)
    (e : I → Fin 5 → L) (a c : P → Fin 5 → k) (ha : ∀ p, a p ≠ 0) :
    ∃ s : Finset ℕ, s.card ≤ 4 * (2 * d.choose 2 + d) ∧
      ∀ t ∈ Icc 1 M, t ∉ s →
        (∀ i j, Z t (e i) = Z t (e j) → e i = e j) ∧
        (∀ p q, Z t (c p) = Z t (c q) → c p = c q) ∧
        (∀ p, Z t (a p) ≠ 0) := by
  obtain ⟨s,hs,sep⟩ := pair_exceptions M e
  obtain ⟨r,hr,br⟩ := pair_exceptions M c
  let b := univ.biUnion fun p => bad M (a p)
  have hb : b.card ≤ d * 4 := (union_bad M univ a).trans
    (Nat.mul_le_mul_right _ (by rwa [card_univ]))
  refine ⟨s ∪ r ∪ b, ?_, ?_⟩
  · have h₁ := Nat.choose_le_choose 2 he
    have h₂ := Nat.choose_le_choose 2 hp
    have h₃ := card_union_le s r
    have h₄ := card_union_le (s ∪ r) b
    omega
  intro t ht h
  simp only [mem_union, not_or] at h
  refine ⟨sep t ht h.1.1, br t ht h.1.2, fun p hz => h.2 ?_⟩
  exact mem_biUnion.mpr ⟨p, mem_univ _, mem_bad.mpr ⟨ht,ha p,hz⟩⟩

#print axioms exceptions
end
end Buchi.S2.ProjectChoice
