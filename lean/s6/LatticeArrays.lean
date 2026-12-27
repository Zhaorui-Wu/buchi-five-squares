import LatticeSplit
import LatticeFibres

open Arithmetic.WittCoordinateVanishing.Buchi06
open Buchi.S9 Buchi.S10

namespace Buchi.S6.Lattice
noncomputable section

def mesh (p : ℕ) : ℝ := (BuchiS8.A : ℝ) * (p : ℝ)^21 / 27

theorem mesh_huge (p : ℕ) [hp : Fact p.Prime] : 10 ^ 50 ≤ mesh p := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have h : (1 : ℝ) ≤ (p : ℝ)^21 := one_le_pow₀ hp'
  unfold mesh BuchiS8.A
  push_cast
  linarith

theorem mesh_large (p : ℕ) [Fact p.Prime] : 100 ≤ mesh p := by linarith [mesh_huge p]

theorem mesh_pos (p : ℕ) [Fact p.Prime] : 0 < mesh p := by linarith [mesh_large p]

def xWeight (p : ℕ) (v : XY) := if v.1.1 = 0 then baseWeight p v else 0
def yWeight (p : ℕ) (v : XY) := if v.1.1 = 0 then 0 else baseWeight p v

def X (p : ℕ) (a : XY →₀ ℕ) : ℝ := Finsupp.weight (xWeight p) a / mesh p
def Y (p : ℕ) (a : XY →₀ ℕ) : ℝ := Finsupp.weight (yWeight p) a / mesh p

theorem weight_split (p : ℕ) (a : XY →₀ ℕ) :
    Finsupp.weight (baseWeight p) a =
      Finsupp.weight (xWeight p) a + Finsupp.weight (yWeight p) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.1.1 = 0 <;> simp [xWeight, yWeight, h]

def arrays (p : ℕ) [Fact p.Prime] : Finset (XY →₀ ℕ) := by
  classical
  exact (contact_finite p).toFinset.filter blank

def spill (p : ℕ) (a : XY →₀ ℕ) : Prop :=
  824*43*BuchiS8.A*p^21 < 1000*27*Finsupp.weight (secondEnergy p) (a.mapDomain slotEquiv)

def discarded (p : ℕ) [Fact p.Prime] : Finset (XY →₀ ℕ) := by
  classical
  exact (arrays p).filter (spill p)

variable (p : ℕ) [Fact p.Prime]

theorem X_nonneg (a : XY →₀ ℕ) : 0 ≤ X p a :=
  div_nonneg (Nat.cast_nonneg _) (mesh_pos p).le

theorem Y_nonneg (a : XY →₀ ℕ) : 0 ≤ Y p a :=
  div_nonneg (Nat.cast_nonneg _) (mesh_pos p).le

theorem mem_arrays (a : XY →₀ ℕ) :
    a ∈ arrays p ↔ a ∈ contactSet p ∧ blank a := by
  classical
  simp [arrays]

theorem mem_discarded (a : XY →₀ ℕ) :
    a ∈ discarded p ↔ a ∈ arrays p ∧ spill p a := by
  classical
  simp [discarded]

theorem normalized (a : XY →₀ ℕ) :
    (2 * BuchiS8.A * p ^ 21 : ℕ) - (Finsupp.weight (baseWeight p) a : ℝ) =
      (54 - X p a - Y p a) * mesh p := by
  rw [sub_mul, sub_mul, X, Y, div_mul_cancel₀ _ (mesh_pos p).ne',
    div_mul_cancel₀ _ (mesh_pos p).ne', weight_split]
  unfold mesh
  push_cast
  ring

theorem fill_contact (a : XY →₀ ℕ) (ha : blank a) (m n : ℕ) :
    fill a m n ∈ contactSet p ↔ a ∈ arrays p ∧
      Finsupp.weight (baseWeight p) a + m + n ≤ 2 * BuchiS8.A * p ^ 21 := by
  rw [mem_arrays]
  simp only [contactSet, Set.mem_ofPred_eq, degree_fill, energy_fill, ha, and_true]
  omega

theorem fill_discarded (a : XY →₀ ℕ) (ha : blank a) (m n : ℕ) :
    fill a m n ∈ badSet p ↔ a ∈ discarded p ∧
      Finsupp.weight (baseWeight p) a + m + n ≤ 2 * BuchiS8.A * p ^ 21 := by
  rw [mem_discarded]
  simp only [badSet, Set.mem_ofPred_eq, fill_contact p a ha, second_fill, spill]
  tauto

private theorem count_by_arrays (s : Finset (XY →₀ ℕ)) (t : Set (XY →₀ ℕ))
    (hb : ∀ a ∈ s, blank a)
    (hf : ∀ a, blank a → ∀ m n, fill a m n ∈ t ↔ a ∈ s ∧
      Finsupp.weight (baseWeight p) a + m + n ≤ 2 * BuchiS8.A * p ^ 21) :
    t.ncard = ∑ a ∈ s, total 54 (mesh p) (X p a) (Y p a) := by
  let width (a : XY →₀ ℕ) : ℝ :=
    (2 * BuchiS8.A * p ^ 21 : ℕ) - (Finsupp.weight (baseWeight p) a : ℝ)
  have hw (a : XY →₀ ℕ) (m n : ℕ) :
      (m : ℝ) + n ≤ width a ↔
        Finsupp.weight (baseWeight p) a + m + n ≤ 2 * BuchiS8.A * p ^ 21 := by
    unfold width
    rw [le_sub_iff_add_le, add_comm ((m : ℝ) + n), ← add_assoc]
    norm_cast
  refine sum_total s width 54 (mesh p) (X p) (Y p) (fun a _ => normalized p a) t fill ?_ ?_ ?_
  · intro a ha m n h
    exact (hf a (hb a ha) m n).mpr ⟨ha, (hw a m n).mp h⟩
  · exact fun a ha b hb' => fill_inj (hb a ha) (hb b hb')
  · intro z hz
    have h := (hf _ (strip_blank z) (z u0) (z v0)).mp (by rwa [fill_strip])
    exact ⟨stripBase z, h.1, z u0, z v0, (hw _ _ _).mpr h.2, fill_strip z⟩

theorem contact_count :
    (contactSet p).ncard = ∑ a ∈ arrays p, total 54 (mesh p) (X p a) (Y p a) :=
  count_by_arrays p _ _ (fun a ha => ((mem_arrays p a).mp ha).2) (fill_contact p)

theorem bad_count :
    (badSet p).ncard = ∑ a ∈ discarded p, total 54 (mesh p) (X p a) (Y p a) :=
  count_by_arrays p _ _
    (fun a ha => ((mem_arrays p a).mp ((mem_discarded p a).mp ha).1).2) (fill_discarded p)

/-- The auxiliary degree filter is redundant on positive slots: for levels j ≥ 1,
the energy j p^j dominates p^j. This is the array domain for the simplex comparison. -/
theorem arrays_iff (a : XY →₀ ℕ) :
    a ∈ arrays p ↔ blank a ∧
      Finsupp.weight (energy p) a ≤ 43 * BuchiS8.A * p ^ 21 / 27 := by
  rw [mem_arrays]
  refine ⟨fun h => ⟨h.2, h.1.2⟩, ?_⟩
  rintro ⟨hb, he⟩
  have hd : Finsupp.weight (baseWeight p) a ≤ Finsupp.weight (energy p) a := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
    have hj : 1 ≤ i.1.2 := by
      by_contra! h
      have hj : i.1.2 = 0 := by omega
      apply (Finsupp.mem_support_iff.mp hi)
      rcases i with ⟨⟨k,j⟩,hk⟩
      change j = 0 at hj
      subst j
      fin_cases k
      · exact hb.1
      · exact hb.2
    exact Nat.le_mul_of_pos_left _ hj
  refine ⟨⟨hd.trans (he.trans ?_), he⟩, hb⟩
  rw [Nat.mul_assoc, Nat.mul_assoc]
  omega

theorem arrays_pos : 0 < ((arrays p).card : ℝ) := by
  have h : (0 : XY →₀ ℕ) ∈ arrays p := by
    rw [arrays_iff]
    simp [blank]
  exact_mod_cast Finset.card_pos.mpr ⟨_, h⟩

#print axioms contact_count
#print axioms bad_count
end
end Buchi.S6.Lattice
