import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

namespace Buchi.S9

variable {L E : Type*} [Field L] [Field E] [Algebra L E]
    {α β ι J : Type*} [Fintype α] [Fintype β] [Fintype ι] [Fintype J]
    {d : ℕ}

/-- Lift a polynomially generated independent family to the free polynomial ring.
    The bound only charges the coefficients' transcendence degree once. -/
theorem independent_in_adjoin_bound {x : α → E} (hx : AlgebraicIndependent L x)
    (F : IntermediateField L E) (hF : Algebra.trdeg L F ≤ d) (y : β → E)
    (hy : ∀ i, x i ∈ Algebra.adjoin F (Set.range y)) :
    Fintype.card α ≤ d + Fintype.card β := by
  let z := y ∘ (Fintype.equivFin β).symm
  have he : Set.range z = Set.range y := by
    simp [z, Set.range_comp]
  have hp (i) : ∃ P : MvPolynomial (Fin (Fintype.card β)) F,
      MvPolynomial.aeval z P = x i := by
    rw [← he, Algebra.adjoin_range_eq_range_aeval] at hy
    exact hy i
  choose P hP using hp
  have hP' : AlgebraicIndependent L P := by
    apply AlgebraicIndependent.of_comp ((MvPolynomial.aeval z).restrictScalars L)
    rw [show ((MvPolynomial.aeval z : MvPolynomial _ F →ₐ[F] E).restrictScalars L) ∘ P = x
      from funext hP]
    exact hx
  have hb : Algebra.trdeg L (MvPolynomial (Fin (Fintype.card β)) F) ≤
      ↑(d + Fintype.card β) := by
    rw [← trdeg_add_eq L F, Nat.cast_add]
    exact add_le_add hF (by simp [Cardinal.mk_fintype])
  have hn := hP'.lift_cardinalMk_le_trdeg.trans (Cardinal.lift_le.mpr hb)
  simp [Cardinal.mk_fintype] at hn
  exact_mod_cast hn

/-- Recovery of the pivot column of A. All right-hand sides may depend
    polynomially on the same extra parameters c, with coefficients in F. -/
theorem incidence_parametric {A : (α × J) → E} (hA : AlgebraicIndependent L A)
    (F : IntermediateField L E) (hF : Algebra.trdeg L F ≤ d)
    {b : J → E} (hb : ∀ j, b j ∈ F) {l : J} (hl : b l ≠ 0)
    (c : β → E) (hsize : d + Fintype.card β < Fintype.card α)
    (hrow : ∀ i, (∑ j, A (i,j) * b j) ∈ Algebra.adjoin F (Set.range c)) : False := by
  classical
  let J' := {j : J // j ≠ l}
  let y : (α × J') ⊕ β → E := Sum.elim (fun ij => A (ij.1, ij.2.val)) c
  let S := Algebra.adjoin F (Set.range y)
  have hy (i : α) (j : J) (hj : j ≠ l) : A (i,j) ∈ S :=
    Algebra.subset_adjoin ⟨Sum.inl (i, ⟨j,hj⟩), rfl⟩
  have hsub : Algebra.adjoin F (Set.range c) ≤ S := by
    apply Algebra.adjoin_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨Sum.inr j,rfl⟩
  have hbase (a : E) (ha : a ∈ F) : a ∈ S := S.algebraMap_mem ⟨a,ha⟩
  have hall (ij : α × J) : A ij ∈ S := by
    obtain ⟨i,j⟩ := ij
    by_cases hj : j = l
    · subst j
      have hrest : (∑ j ∈ Finset.univ.erase l, A (i,j) * b j) ∈ S :=
        S.sum_mem fun j hj => S.mul_mem (hy i j (Finset.mem_erase.mp hj).1) (hbase _ (hb j))
      have h := S.sub_mem (hsub (hrow i)) hrest
      rw [← Finset.add_sum_erase _ (fun j => A (i,j) * b j) (Finset.mem_univ l),
        add_sub_cancel_right] at h
      have h' := S.mul_mem h (hbase _ (F.inv_mem (hb l)))
      rwa [mul_assoc, mul_inv_cancel₀ hl, mul_one] at h'
    exact hy i j hj
  have hh := independent_in_adjoin_bound hA F hF y hall
  have hcount : Fintype.card J' + 1 = Fintype.card J := by
    have hp : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨l⟩
    simpa [J', Ne] using Nat.sub_add_cancel hp
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_prod, ← hcount, Nat.mul_add,
    Nat.mul_one] at hh
  omega

variable {A : (Option ι × J) → E} {b : J → E} {l : J}

/-- Bounded case: all row sums vanish after taking residues. -/
theorem incidence_bounded (hA : AlgebraicIndependent L A) (F : IntermediateField L E)
    (hF : Algebra.trdeg L F ≤ ↑(Fintype.card ι))
    (hb : ∀ j, b j ∈ F) (hl : b l ≠ 0)
    (hrow : ∀ i, (∑ j, A (i,j) * b j) = 0) : False := by
  refine incidence_parametric hA F hF hb hl (fun _ : Empty => 0) (by simp) ?_
  intro i
  rw [hrow i]
  exact zero_mem _

/-- Unbounded case: the one extra parameter is the sum in row k itself.
    This does not divide by it or impose any condition on z k. -/
theorem incidence_unbounded (hA : AlgebraicIndependent L A) (F : IntermediateField L E)
    (hF : Algebra.trdeg L F < ↑(Fintype.card ι))
    (hb : ∀ j, b j ∈ F) (hl : b l ≠ 0) (z : ι → E) (hz : ∀ i, z i ∈ F)
    (k : ι) (hzero : (∑ j, A (none,j) * b j) = 0)
    (hrow : ∀ i, i ≠ k → (∑ j, A (some i,j) * b j) =
      z i * ∑ j, A (some k,j) * b j) : False := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨k⟩)).ne'
  rw [hm, Nat.cast_succ, Cardinal.lt_natCast_add_one_iff] at hF
  let c := fun _ : Unit => ∑ j, A (some k,j) * b j
  refine incidence_parametric hA F hF hb hl c (by simp [hm]) ?_
  have hk : (∑ j, A (some k,j) * b j) ∈ Algebra.adjoin F (Set.range c) :=
    Algebra.subset_adjoin ⟨(), rfl⟩
  rintro (_ | i)
  · rw [hzero]
    exact zero_mem _
  by_cases hi : i = k
  · subst i
    exact hk
  rw [hrow i hi]
  exact mul_mem ((Algebra.adjoin F (Set.range c)).algebraMap_mem ⟨z i, hz i⟩) hk

#print axioms incidence_bounded
#print axioms incidence_unbounded

end Buchi.S9
