import LatticeOffending

open Arithmetic.WittCoordinateVanishing.Buchi06

namespace Buchi.S6.Lattice
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem fill_offending (a : XY →₀ ℕ) (ha : blank a) (m r : ℕ) :
    fill a m r ∈ offending p ↔ a ∈ arrays p ∧
      ∃ j < gRows p a, r < gCols p a j ∧ gExponent p a j = m := by
  have hbase : fill a m r baseG = m := by
    change fill a m r u0 = _
    simp [fill, ha.1, uv]
  rw [offending, Set.mem_ofPred_eq, hbase, energy_fill, arrays_iff]
  simp only [x_fill, y_fill]
  constructor
  · rintro ⟨he, hm, w, hw, hx, hy⟩
    let j := w - lowOrder p
    have hj : lowOrder p + j = w := Nat.add_sub_of_le hw
    have hv : viable p a j := by unfold viable; omega
    have hg : gExponent p a j = m := by unfold gExponent; omega
    refine ⟨⟨ha, he⟩, j, (lt_gRows p a j hv).mpr ⟨by omega, by rwa [hg]⟩,
      (lt_gCols p a j r).mpr ⟨hv, by rwa [hj]⟩, hg⟩
  · rintro ⟨⟨_, he⟩, j, hj, hr, rfl⟩
    obtain ⟨hv, hy⟩ := (lt_gCols p a j r).mp hr
    refine ⟨he, ((lt_gRows p a j hv).mp hj).2, lowOrder p + j, by omega, ?_, hy⟩
    exact Nat.add_sub_of_le hv

theorem offending_count :
    (offending p).ncard =
      ∑ a ∈ arrays p, ∑ j ∈ Finset.range (gRows p a), gCols p a j := by
  refine sum_fibres_injOn (arrays p) (gRows p) (gCols p) (offending p) (gFill p) ?_ ?_ ?_
  · intro a ha j hj r hr
    exact (fill_offending p a ((mem_arrays p a).mp ha).2 _ _).mpr
      ⟨ha, j, hj, hr, rfl⟩
  · intro a ha b hb j r j' r' hr hr' h
    obtain ⟨rfl, hg, rfl⟩ := fill_inj ((mem_arrays p a).mp ha).2
      ((mem_arrays p b).mp hb).2 _ _ _ _ h
    have hv := ((lt_gCols p a j r).mp hr).1
    have hv' := ((lt_gCols p a j' r).mp hr').1
    unfold viable at hv hv'
    unfold gExponent at hg
    exact ⟨rfl, by omega, rfl⟩
  · intro z hz
    obtain ⟨ha, j, hj, hr, hg⟩ :=
      (fill_offending p _ (strip_blank z) (z u0) (z v0)).mp (by rwa [fill_strip])
    exact ⟨stripBase z, ha, j, hj, z v0, hr, by rw [gFill, hg, fill_strip]⟩

/-- At each of the four centers the number of orders is capped by the
available columns. The combined rank is capped by the same number again. -/
def rowCut (i : Fin 5) (a : XY →₀ ℕ) (j : ℕ) :=
  let c := gCols p a j
  min c ((4 - i.val) * min c (ordinaryOrders 10.83 (mesh p) (Y p a)) +
    i.val * min c (priorOrders 10.83 (0.801880 * 27) (mesh p) (Y p a)))

def cutCount (i : Fin 5) :=
  ∑ a ∈ arrays p, ∑ j ∈ Finset.range (gRows p a), rowCut p i a j

omit [Fact p.Prime] in
theorem gCols_upper (i : Fin 5) (a : XY →₀ ℕ) (j : ℕ) :
    gCols p a j ≤ rowCut p i a j +
      contactRow 54 10.83 (0.801880 * 27) (mesh p) (Y p a) (halfDegree 10.83 (mesh p) j)
        i.val := by
  rw [contactRow_eq_capped (Nat.le_of_lt_succ i.isLt)]
  simp only [rowCut, gCols]
  split <;> omega

theorem offending_upper (i : Fin 5) :
    (offending p).ncard ≤ cutCount p i + costCount p i := by
  rw [offending_count, cutCount, costCount, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [contactCost, ← gRows, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => gCols_upper p i a j

open MvPolynomial Module

def offendingSpace (k : Type) [Field k] : Submodule k (MvPolynomial XY k) :=
  restrictSupport k (offending p)

instance offendingSpace_finite (k : Type) [Field k] :
    FiniteDimensional k (offendingSpace p k) := by
  have := (offending_finite p).to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport k (offending p))

theorem offending_rank (k : Type) [Field k] (i : Fin 5) :
    finrank k (offendingSpace p k) ≤ cutCount p i + costCount p i := by
  rw [show finrank k (offendingSpace p k) = (offending p).ncard from
    Module.finrank_eq_nat_card_basis (basisRestrictSupport k (offending p))]
  exact offending_upper p i

#print axioms offending_rank
end
end Buchi.S6.Lattice
