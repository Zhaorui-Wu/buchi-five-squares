import LatticeGap
import ContactWitness

open Arithmetic.WittCoordinateVanishing.Buchi06
open Module MvPolynomial

namespace Buchi.S6.Lattice
noncomputable section

variable (p : ℕ) [Fact p.Prime]

/-- Coefficient indices after changing to a fixed mark system. -/
def lowSet : Set (XY →₀ ℕ) :=
  {a | a ∈ contactSet p ∧ (Finsupp.weight (xWeight p) a : ℝ) < 10.83 * mesh p}

theorem low_finite : (lowSet p).Finite :=
  (contact_finite p).subset (fun _ ha => ha.1)

omit [Fact p.Prime] in
theorem x_fill (a : XY →₀ ℕ) (m n : ℕ) :
    Finsupp.weight (xWeight p) (fill a m n) = Finsupp.weight (xWeight p) a + m := by
  rw [fill, map_add, map_add, Finsupp.weight_single, Finsupp.weight_single]
  simp [xWeight, baseWeight, u0, v0]

omit [Fact p.Prime] in
theorem y_fill (a : XY →₀ ℕ) (m n : ℕ) :
    Finsupp.weight (yWeight p) (fill a m n) = Finsupp.weight (yWeight p) a + n := by
  rw [fill, map_add, map_add, Finsupp.weight_single, Finsupp.weight_single]
  simp [yWeight, baseWeight, u0, v0]

theorem low_fill (a : XY →₀ ℕ) (ha : blank a) (m n : ℕ) :
    fill a m n ∈ lowSet p ↔ a ∈ arrays p ∧ m < ⌈(10.83 - X p a) * mesh p⌉₊ ∧
      n < closedCount ((54 - X p a - Y p a) * mesh p - m) := by
  rw [lowSet, Set.mem_ofPred_eq, fill_contact p a ha, x_fill, Nat.cast_add, Nat.lt_ceil,
    lt_closedCount, ← normalized p a, sub_mul, X, div_mul_cancel₀ _ (mesh_pos p).ne']
  have h : (n : ℝ) ≤ (2 * BuchiS8.A * p ^ 21 : ℕ) - (Finsupp.weight (baseWeight p) a : ℝ) - m ↔
      Finsupp.weight (baseWeight p) a + m + n ≤ 2 * BuchiS8.A * p ^ 21 := by
    rw [le_sub_iff_add_le, le_sub_iff_add_le, add_comm (n : ℝ), add_comm (_ + _), ← add_assoc]
    norm_cast
  rw [h, lt_sub_iff_add_lt, add_comm (m : ℝ)]
  tauto

theorem low_count (i : Fin 5) : (lowSet p).ncard = lowCount p i := by
  refine sum_fibres (arrays p) (fun a => ⌈(10.83 - X p a) * mesh p⌉₊)
    (fun a m => closedCount ((54 - X p a - Y p a) * mesh p - m)) (lowSet p) fill ?_ ?_ ?_
  · intro a ha m hm n hn
    exact (low_fill p a ((mem_arrays p a).mp ha).2 m n).mpr ⟨ha, hm, hn⟩
  · exact fun a ha b hb => fill_inj ((mem_arrays p a).mp ha).2 ((mem_arrays p b).mp hb).2
  · intro z hz
    have h := (low_fill p _ (strip_blank z) (z u0) (z v0)).mp (by rwa [fill_strip])
    exact ⟨stripBase z, h.1, z u0, h.2.1, z v0, h.2.2, fill_strip z⟩

theorem low_rank {k : Type} [Field k]
    (L : Fin 5 → MvPolynomial XY k →ₗ[k] MvPolynomial XY k) (i : Fin 5)
    (hs : ∀ f ∈ contactSpace k p, ∀ a ∈ (L i f).support, a ∈ lowSet p) :
    codim (contactKernels p L i) ≤ lowCount p i := by
  have := (low_finite p).to_subtype
  let A := restrictSupport k (lowSet p)
  have hA : FiniteDimensional k A :=
    Module.Finite.of_basis (basisRestrictSupport k (lowSet p))
  have hr : LinearMap.range ((L i).domRestrict (contactSpace k p)) ≤ A := by
    rintro _ ⟨f, rfl⟩
    unfold A
    rw [mem_restrictSupport_iff]
    exact fun ⦃a⦄ ha => hs f.val f.property a ha
  apply low_cap
  refine (Submodule.finrank_mono hr).trans ?_
  rw [← low_count p i, show finrank k A = (lowSet p).ncard from
    Module.finrank_eq_nat_card_basis (basisRestrictSupport k (lowSet p))]

omit [Fact p.Prime] in
theorem low_threshold (r : ℕ) :
    r < (1083 * BuchiS8.A * p ^ 21 + 2699) / 2700 ↔ (r : ℝ) < 10.83 * mesh p := by
  have h : r < (1083 * BuchiS8.A * p ^ 21 + 2699) / 2700 ↔
      2700 * r < 1083 * BuchiS8.A * p ^ 21 := by omega
  rw [h]
  have h' : 2700 * r < 1083 * BuchiS8.A * p ^ 21 ↔
      2700 * (r : ℝ) < 1083 * (BuchiS8.A : ℝ) * (p : ℝ) ^ 21 := by norm_cast
  rw [h', mesh]
  constructor <;> intro hr <;> linarith

#print axioms low_rank
end
end Buchi.S6.Lattice
