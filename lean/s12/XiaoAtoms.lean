import Mathlib

/-! Inverting the upper products in the rational parametrization preceding
Xiao's equations. Prescribing one product or one atom at each position of
a finite poset is a triangular system, not an integrality or coprimality test. -/

open scoped Classical
namespace Buchi.Xiao
noncomputable section
variable {I : Type*} [PartialOrder I] [Fintype I]

private def higher (i : I) := Finset.univ.filter fun j => i < j

private theorem mem_higher {i j : I} : j ∈ higher i ↔ i < j := by
  simp [higher]

private lemma upper_product [DecidableLE I] (i : I) (x : I → ℚ) :
    (∏ j ∈ Finset.univ.filter (fun j => i ≤ j), x j) =
      x i * ∏ j ∈ higher i, x j := by
  have he : Finset.univ.filter (fun j => i ≤ j) = insert i (higher i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,mem_higher]
    rw [eq_comm,or_comm]
    exact le_iff_lt_or_eq
  rw [he,Finset.prod_insert (by simp [higher])]

/-- Prescribe upper products on P, and the atom itself off P. The data need
only be positive where they are used. -/
theorem recover_products [DecidableLE I] (P : I → Prop) (w f : I → ℚ)
    (hw : ∀ i, P i → 0 < w i) (hf : ∀ i, ¬P i → 0 < f i) :
    ∃! x : I → ℚ, (∀ i, 0 < x i) ∧
      (∀ i, P i → (∏ j ∈ Finset.univ.filter (fun j => i ≤ j), x j) = w i) ∧
      (∀ i, ¬P i → x i = f i) := by
  let step (i : I) (y : ∀ j : I, i < j → ℚ) :=
    if P i then w i / (∏ j ∈ (higher i).attach, y j.val (mem_higher.mp j.property)) else f i
  let x : I → ℚ := WellFoundedGT.fix (motive := fun _ => ℚ) step
  have hx (i : I) : x i = if P i then w i / (∏ j ∈ higher i, x j) else f i := by
    rw [← Finset.prod_attach (higher i) x]
    exact WellFoundedGT.fix_eq (motive := fun _ => ℚ) step i
  have hpos (i : I) : 0 < x i := by
    induction i using WellFoundedGT.induction with
    | ind i ih =>
      rw [hx]
      split
      · exact div_pos (hw i ‹_›) (Finset.prod_pos fun j hj => ih j (mem_higher.mp hj))
      · exact hf i ‹_›
  have hn (i : I) : (∏ j ∈ higher i, x j) ≠ 0 :=
    (Finset.prod_pos fun j _ => hpos j).ne'
  refine ⟨x,⟨hpos,?_,?_⟩,?_⟩
  · intro i hi
    rw [upper_product, hx i, ite_eq_left hi, div_mul_cancel₀ _ (hn i)]
  · intro i hi
    rw [hx i,ite_eq_right hi]
  · rintro y ⟨_,hy,hy'⟩
    funext i
    induction i using WellFoundedGT.induction with
    | ind i ih =>
      rw [hx i]
      split
      · rename_i hi
        have he := hy i hi
        rw [upper_product,Finset.prod_congr rfl (fun j hj => ih j (mem_higher.mp hj))] at he
        exact (eq_div_iff (hn i)).mpr he
      · exact hy' i ‹_›

/-- In the five-mark problem the target upper products are prescribed at
the empty set, singletons and pairs. All remaining sixteen atoms are free. -/
theorem recover_atoms (w f : Finset (Fin 5) → ℚ)
    (hw : ∀ A, A.card ≤ 2 → 0 < w A) (hf : ∀ A, 3 ≤ A.card → 0 < f A) :
    ∃! s : Finset (Fin 5) → ℚ, (∀ A, 0 < s A) ∧
      (∀ A, A.card ≤ 2 → (∏ E ∈ Finset.univ.filter (fun E => A ⊆ E), s E) = w A) ∧
      (∀ A, 3 ≤ A.card → s A = f A) := by
  have h := recover_products (fun A => A.card ≤ 2) w f hw (fun A ha => hf A (by omega))
  simpa only [not_le,Nat.lt_iff_add_one_le] using! h

theorem free_atom_count :
    (Finset.univ.filter (fun E : Finset (Fin 5) => 3 ≤ E.card)).card = 16 := by decide

#print axioms recover_atoms
#print axioms free_atom_count
end
end Buchi.Xiao
