import Mathlib

/-! §6. Sorting one block in the discrete simplex. The same formulas apply
to both blocks of 21 entries. Equal entries cause no loss in the forward
injection; the reverse injection uses strictly positive gaps. -/

open Finset
namespace Buchi.S6.MeanSort
noncomputable section

variable {n : ℕ}

/-- The entry after i, with a zero appended to the block. -/
def after (s : Fin n → ℕ) (i : Fin n) : ℕ :=
  if h : i.val + 1 < n then s ⟨i.val+1, h⟩ else 0

def gap (s : Fin n → ℕ) (i : Fin n) : ℕ := s i - after s i

def tail (g : Fin n → ℕ) (i : Fin n) : ℕ := ∑ j ∈ Ici i, g j

private theorem tail_step (g : Fin n → ℕ) (i : Fin n) :
    tail g i = g i + ∑ j ∈ Ioi i, g j := by
  rw [tail, ← Ioi_insert, sum_insert (by simp)]

private theorem tail_after (g : Fin n → ℕ) (i : Fin n) :
    tail g i = g i + after (tail g) i := by
  rw [tail_step, after]
  split
  next h =>
    have he : Ioi i = Ici (⟨i.val + 1,h⟩ : Fin n) := by
      ext j
      simp only [mem_Ioi, mem_Ici, Fin.lt_def, Fin.le_def]
      omega
    rw [he]
    rfl
  next h =>
    have he : Ioi i = ∅ := by
      ext j
      simp only [mem_Ioi, Fin.lt_def, notMem_empty, iff_false]
      omega
    rw [he, sum_empty]

theorem gap_tail (g : Fin n → ℕ) : gap (tail g) = g := by
  funext i
  rw [gap, tail_after g i, Nat.add_sub_cancel]

theorem tail_gap {s : Fin n → ℕ} (hs : Antitone s) : tail (gap s) = s := by
  funext i
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    rw [tail_after, gap, after, after]
    split
    next h =>
      let j : Fin n := ⟨i.val+1,h⟩
      have hij : i < j := Nat.lt_succ_self _
      rw [ih j hij, Nat.sub_add_cancel (hs hij.le)]
    next => simp

theorem strict_tail {g : Fin n → ℕ} (hg : ∀ i, 0 < g i) : StrictAnti (tail g) := by
  intro i j hij
  rw [tail_step g i, tail]
  refine lt_of_le_of_lt (sum_le_sum_of_subset ?_) (Nat.lt_add_of_pos_left (hg i))
  intro k hk
  exact mem_Ioi.mpr (hij.trans_le (mem_Ici.mp hk))

theorem sum_tail (g : Fin n → ℕ) :
    ∑ i, tail g i = ∑ i, (i.val+1) * g i := by
  have h (i : Fin n) : Ici i = univ.filter (i ≤ ·) := by ext; simp
  simp_rw [tail, h, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter, show univ.filter (· ≤ j) = Iic j by ext; simp,
    sum_const, Fin.card_Iic, smul_eq_mul]

/-- Position in the sorted list ↦ original index. Ties use the smaller
original index first. -/
def order (x : Fin n → ℕ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i => OrderDual.toDual (x i))

theorem descending (x : Fin n → ℕ) : Antitone (x ∘ order x) :=
  Tuple.monotone_sort (fun i => OrderDual.toDual (x i))

def encode (x : Fin n → ℕ) : Equiv.Perm (Fin n) × (Fin n → ℕ) :=
  (order x, gap (x ∘ order x))

def decode (d : Equiv.Perm (Fin n) × (Fin n → ℕ)) : Fin n → ℕ :=
  tail d.2 ∘ d.1.symm

theorem decode_encode (x : Fin n → ℕ) : decode (encode x) = x := by
  funext i
  simp [decode, encode, tail_gap (descending x)]

theorem encode_injective : Function.Injective (encode (n := n)) :=
  Function.LeftInverse.injective decode_encode

theorem encode_decode (d : Equiv.Perm (Fin n) × (Fin n → ℕ))
    (h : ∀ i, 0 < d.2 i) : encode (decode d) = d := by
  have hs : decode d ∘ d.1 = tail d.2 := by ext; simp [decode]
  have hstr : StrictAnti (decode d ∘ d.1) := by rw [hs]; exact strict_tail h
  have he : d.1 = order (decode d) := by
    apply Tuple.eq_sort_iff.mpr
    refine ⟨hstr.antitone, ?_⟩
    exact fun i j hij e => False.elim ((hstr hij).ne' e)
  rw [encode, ← he, hs, gap_tail]

theorem decode_injOn :
    Set.InjOn (decode (n := n)) {d | ∀ i, 0 < d.2 i} := by
  intro d hd e he h
  exact (encode_decode d hd).symm.trans ((congrArg encode h).trans (encode_decode e he))

theorem sum_decode (d : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    ∑ i, decode d i = ∑ i, (i.val+1) * d.2 i :=
  (Equiv.sum_comp d.1.symm (tail d.2)).trans (sum_tail d.2)

theorem max_decode (d : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    univ.sup (decode d) = ∑ i, d.2 i := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    exact sum_le_sum_of_subset (subset_univ _)
  · cases n with
    | zero => simp
    | succ m =>
      apply le_trans _ (Finset.le_sup (f := decode d) (mem_univ (d.1 0)))
      simp [decode, tail]

theorem sum_encode (x : Fin n → ℕ) :
    ∑ i, x i = ∑ i, (i.val+1) * (encode x).2 i := by
  simpa only [decode_encode] using sum_decode (encode x)

theorem max_encode (x : Fin n → ℕ) :
    univ.sup x = ∑ i, (encode x).2 i := by
  simpa only [decode_encode] using max_decode (encode x)

#print axioms encode_injective
#print axioms decode_injOn
#print axioms sum_encode
#print axioms max_encode
end
end Buchi.S6.MeanSort
