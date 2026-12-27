import PaperRanks

open Arithmetic.WittCoordinateVanishing.Buchi06
namespace Buchi.S6
noncomputable section
open Buchi.S6.Lattice

variable (p : ℕ) [Fact p.Prime]
local notation "B" => (squareBlocks p)

/-- The complete G monomial (including the base exponent) and the positive
    complementary exponents are fixed within one block. -/
def squareU (b : B) : ℕ := gExponent p b.val.1 b.val.2

def squareTag (b : B) : Σ _ : XY →₀ ℕ, ℕ := ⟨b.val.1, squareU p b⟩

def squareWidth (i : Fin 5) (b : B) : ℕ :=
  min (secondCap p b) (∑ j : Fin 4, fourOrders i (secondOrd p b) (secondPrior p b) j)

theorem squareWidth_le (i : Fin 5) (b : B) : squareWidth p i b ≤ secondCap p b :=
  min_le_left _ _

theorem squareBlank (b : B) : blank b.val.1 :=
  ((mem_arrays p _).mp (Finset.mem_sigma.mp b.property).1).2

theorem squareU_lt (b : B) (hb : 0 < secondCap p b) : squareU p b < squareOrder p :=
  ((lt_gRows p _ _ ((lt_gCols p b.val.1 b.val.2 0).mp hb).1).mp
    (Finset.mem_range.mp (Finset.mem_sigma.mp b.property).2)).2

theorem squareCol_mem (b : B) {r : ℕ} (hr : r < secondCap p b) :
    fill b.val.1 (squareU p b) r ∈ offending p := by
  obtain ⟨ha,hj⟩ := Finset.mem_sigma.mp b.property
  exact (fill_offending p _ (squareBlank p b) _ _).mpr
    ⟨ha, b.val.2, Finset.mem_range.mp hj, hr, rfl⟩

/-- The half-degree is recovered from the tag for every nonempty block.
    For zero-capacity blocks the truncated subtraction need not be injective. -/
theorem squareTag_inj {b b' : B} (hb : 0 < secondCap p b) (hb' : 0 < secondCap p b')
    (h : squareTag p b = squareTag p b') : b = b' := by
  have hv := ((lt_gCols p b.val.1 b.val.2 0).mp hb).1
  have hv' := ((lt_gCols p b'.val.1 b'.val.2 0).mp hb').1
  rcases b with ⟨⟨a,j⟩,ha⟩
  rcases b' with ⟨⟨a',j'⟩,ha'⟩
  change (⟨a, gExponent p a j⟩ : Σ _ : XY →₀ ℕ, ℕ) = ⟨a', gExponent p a' j'⟩ at h
  change viable p a j at hv
  change viable p a' j' at hv'
  have he : a = a' := congrArg Sigma.fst h
  subst a'
  have hg : gExponent p a j = gExponent p a j' :=
    congrArg (fun z : Σ _ : XY →₀ ℕ, ℕ => z.2) h
  unfold viable at hv hv'
  unfold gExponent at hg
  have hj : j = j' := by omega
  subst j'
  rfl

theorem squareCol_inj {b b' : B} (hb : 0 < secondCap p b) (hb' : 0 < secondCap p b')
    {r r' : ℕ}
    (h : fill b.val.1 (squareU p b) r = fill b'.val.1 (squareU p b') r') :
    b = b' ∧ r = r' := by
  obtain ⟨ha, hu, hr⟩ := fill_inj (squareBlank p b) (squareBlank p b') _ _ _ _ h
  refine ⟨squareTag_inj p hb hb' ?_, hr⟩
  rw [squareTag, squareTag, ha, hu]

theorem squareSqRow_inj {b b' : B} (hb : 0 < secondCap p b) (hb' : 0 < secondCap p b')
    {r r' : ℕ}
    (h : fill b.val.1 (squareU p b) (2*r + Finsupp.weight (yWeight p) b.val.1) =
      fill b'.val.1 (squareU p b') (2*r' + Finsupp.weight (yWeight p) b'.val.1)) :
    b = b' ∧ r = r' := by
  obtain ⟨rfl, he⟩ := squareCol_inj p hb hb' h
  exact ⟨rfl, by omega⟩

theorem squareOrd_iff (b : B) (m : ℕ) :
    m < secondOrd p b ↔ m < secondCap p b ∧
      Finsupp.weight (yWeight p) b.val.1 + m < lowOrder p := by
  rw [secondOrd, lt_min_iff, ordinaryOrders, Nat.lt_ceil, sub_mul, Y,
    div_mul_cancel₀ _ (mesh_pos p).ne', lt_sub_iff_add_lt, lowOrder, low_threshold,
    Nat.cast_add, add_comm (m : ℝ)]

theorem squarePrior_iff (b : B) (m : ℕ) :
    m < secondPrior p b ↔ m < secondCap p b ∧
      (Finsupp.weight (yWeight p) b.val.1 + m < lowOrder p ∨
       2*m + Finsupp.weight (yWeight p) b.val.1 < squareOrder p) := by
  rw [secondPrior, lt_min_iff, priorOrders, lt_max_iff, ordinaryOrders,
    Nat.lt_ceil, Nat.lt_ceil, sub_mul, sub_mul, Y, div_mul_cancel₀ _ (mesh_pos p).ne',
    lt_sub_iff_add_lt, lowOrder, low_threshold, Nat.cast_add, add_comm (m : ℝ),
    square_threshold, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  apply and_congr_right
  intro _
  apply or_congr_right
  constructor <;> intro h <;> linarith

#print axioms squareCol_mem
#print axioms squareSqRow_inj
end
end Buchi.S6
