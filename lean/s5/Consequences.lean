import SignedWindow
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-! Consequences of the strict height inequality. Keep the bound symbolic:
the finite search is an algorithm, not an instruction to evaluate a tower. -/
namespace Buchi
open S5

def HeightBound (U : ℕ) : Prop :=
  ∀ z : Fin 5 → ℤ, BuchiFive z → ¬ Consecutive z → ∀ i, (z i).natAbs < U

private def startingAt (z : Fin 5 → ℤ) (v : ℤ) : Prop :=
  ∀ i, z i ^ 2 = (v + (i.val:ℤ)) ^ 2

private theorem starts (z : Fin 5 → ℤ) :
    Consecutive z ↔ startingAt z (z 0) ∨ startingAt z (-z 0) := by
  constructor
  · rintro ⟨v,hv⟩
    have h : z 0 ^ 2 = v^2 := by simpa using hv 0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
    · left; rw [e]; exact hv
    · right; rw [e,neg_neg]; exact hv
  · rintro (h|h) <;> exact ⟨_,h⟩

private instance (z : Fin 5 → ℤ) : Decidable (Consecutive z) := by
  refine @decidable_of_iff _ _ (starts z).symm ?_
  unfold startingAt
  infer_instance

private instance (z : Fin 5 → ℤ) : Decidable (BuchiFive z) := by
  unfold BuchiFive
  infer_instance

/-- A finite enumeration, including all sign choices. -/
def exceptions (U : ℕ) : Finset (Fin 5 → ℤ) :=
  (Fintype.piFinset (fun _ => Finset.Ioo (-(U:ℤ)) (U:ℤ))).filter
    (fun z => BuchiFive z ∧ ¬ Consecutive z)

theorem mem_exceptions {U : ℕ} (h : HeightBound U) (z : Fin 5 → ℤ) :
    z ∈ exceptions U ↔ BuchiFive z ∧ ¬ Consecutive z := by
  rw [exceptions,Finset.mem_filter,and_iff_right_iff_imp]
  rintro ⟨hz,hn⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Ioo,← abs_lt]
  have hi := h z hz hn i
  simpa only [Int.natCast_natAbs] using (Int.ofNat_lt.mpr hi)

#print axioms mem_exceptions

/-- Only the first n values are read. -/
def Sequence (z : ℕ → ℤ) (n : ℕ) : Prop :=
  ∀ i, i+2 < n → z (i+2)^2 - 2*z (i+1)^2 + z i^2 = 2

def TrivialSequence (z : ℕ → ℤ) (n : ℕ) : Prop :=
  ∃ v : ℤ, ∀ i < n, z i^2 = (v + (i:ℤ))^2

variable {z : ℕ → ℤ} {n U : ℕ}

private lemma quad (hz : Sequence z n) (i : ℕ) (hi : i < n) :
    z i^2 = z 0^2 + (i:ℤ)*(z 1^2-z 0^2-1) + (i:ℤ)^2 := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more i ha hb =>
    have e := hz i hi
    rw [ha (by omega),hb (by omega)] at e
    push_cast at e ⊢
    linear_combination e

private def fiveAt (z : ℕ → ℤ) (k : ℕ) (i : Fin 5) := z (k+i.val)

private lemma five_ok (hz : Sequence z n) {k : ℕ} (hk : k+4 < n) :
    BuchiFive (fiveAt z k) :=
  ⟨hz k (by omega),hz (k+1) (by omega),hz (k+2) (by omega)⟩

private lemma propagate (hz : Sequence z n) {k : ℕ} (hk : k+4 < n)
    (h : Consecutive (fiveAt z k)) : TrivialSequence z n := by
  obtain ⟨v,hv⟩ := h
  have h0 : z k^2 = v^2 := by simpa [fiveAt] using hv 0
  have h1 : z (k+1)^2 = (v+1)^2 := by simpa [fiveAt] using hv 1
  rw [quad hz k (by omega)] at h0
  rw [quad hz (k+1) (by omega)] at h1
  push_cast at h1
  refine ⟨v-k,fun i hi => ?_⟩
  rw [quad hz i hi]
  linear_combination (1+(k:ℤ)-i)*h0 + ((i:ℤ)-k)*h1

theorem length_of_height (h : HeightBound U) (hu : 2 ≤ U)
    (hz : Sequence z n) (hn : 2*U+1 ≤ n) : TrivialSequence z n := by
  by_contra ht
  have hsmall (k : ℕ) (hk : k+4 < n) (j : Fin 5) :
      z (k+j.val)^2 < (U:ℤ)^2 := by
    have hi := h _ (five_ok hz hk) (fun e => ht (propagate hz hk e)) j
    rw [← unsigned_sq (z (k+j.val))]
    change ((fiveAt z k j).natAbs:ℤ)^2 < (U:ℤ)^2
    exact pow_lt_pow_left₀ (by exact_mod_cast hi) (by positivity) (by decide)
  have h0 : z 0^2 < (U:ℤ)^2 := hsmall 0 (by omega) 0
  have h1 := hsmall (2*U-4) (by omega) 4
  rw [show (2*U-4)+(4:Fin 5).val = 2*U by change 2*U-4+4=2*U; omega] at h1
  have he : z 0^2 + z (2*U)^2 = 2*z U^2 + 2*(U:ℤ)^2 := by
    rw [quad hz (2*U) (by omega),quad hz U (by omega)]
    push_cast
    ring
  linarith only [he,h0,h1,sq_nonneg (z U)]

#print axioms length_of_height

end Buchi
