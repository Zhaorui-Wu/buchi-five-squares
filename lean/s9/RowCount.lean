import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! §9. Count low rows of the actual finite box by stars and bars.
The weight used for the row cutoff may be smaller than the division weight. -/
namespace Buchi.S9

open Fintype
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w a : ι → ℕ} {P : ℕ}

def lowRows (w a : ι → ℕ) (P : ℕ) : Finset (∀ i, Fin (a i)) :=
  Finset.univ.filter fun x => (∑ i, w i * (x i).val) ≤ P

@[simp] theorem mem_lowRows (x : ∀ i, Fin (a i)) :
    x ∈ lowRows w a P ↔ (∑ i, w i * (x i).val) ≤ P := by simp [lowRows]

theorem lowRows_pos (ha : ∀ i, P < w i * a i) :
    0 < (lowRows w a P).card := by
  have h (i : ι) : 0 < a i := Nat.pos_of_mul_pos_left ((Nat.zero_le P).trans_lt (ha i))
  exact Finset.card_pos.mpr ⟨fun i => ⟨0, h i⟩, mem_lowRows _ |>.mpr (by simp)⟩

private theorem counts (x : Sym (Option ι) P) :
    x.val.count none + (∑ i, x.val.count (some i)) = P := by
  rw [← Fintype.sum_option (fun i => x.val.count i),
    Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _), x.property]

private theorem encode_le (hw : ∀ i, 0 < w i) (ha : ∀ i, P < w i * a i) :
    (P + card ι).choose P ≤ (lowRows w a P).card * ∏ i, w i := by
  classical
  let c (x : Sym (Option ι) P) (i : ι) := x.val.count (some i)
  have hc (x : Sym (Option ι) P) : ∑ i, c x i ≤ P :=
    (Nat.le_add_left _ _).trans (counts x).le
  let row (x : Sym (Option ι) P) : ∀ i, Fin (a i) := fun i =>
    ⟨c x i / w i, by
      rw [Nat.div_lt_iff_lt_mul (hw i), Nat.mul_comm]
      exact lt_of_le_of_lt ((Finset.single_le_sum (f := c x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hc x)) (ha i)⟩
  have hr (x : Sym (Option ι) P) : row x ∈ lowRows w a P := by
    rw [lowRows, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (Finset.sum_le_sum
      (fun i _ => Nat.mul_div_le (c x i) (w i))).trans (hc x)⟩
  let enc (x : Sym (Option ι) P) : ↥(lowRows w a P) × (∀ i, Fin (w i)) :=
    (⟨row x, hr x⟩, fun i => ⟨c x i % w i, Nat.mod_lt _ (hw i)⟩)
  have hinj : Function.Injective enc := by
    intro x y h
    have eq (i : ι) : c x i = c y i := by
      have hd : c x i / w i = c y i / w i :=
        congrArg (fun t => (t.1.val i).val) h
      have hm : c x i % w i = c y i % w i :=
        congrArg (fun t => (t.2 i).val) h
      exact (Nat.mod_add_div (c x i) (w i)).symm.trans
        (by rw [hm, hd, Nat.mod_add_div])
    apply Subtype.ext
    apply Multiset.count_injective
    funext i
    cases i with
    | some j => exact eq j
    | none =>
      have hs := congrArg (fun f : ι → ℕ => ∑ i, f i) (funext eq)
      exact Nat.add_right_cancel ((congrArg (x.val.count none + ·) hs).symm.trans
        ((counts x).trans (counts y).symm))
  have h := Fintype.card_le_of_injective enc hinj
  rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_pi] at h
  simpa only [Fintype.card_fin, show card ι + 1 + P - 1 = P + card ι by omega] using h

/-- In fact the left side may be strengthened to (P+1)^m. -/
theorem lowRows_bound (hw : ∀ i, 0 < w i) (ha : ∀ i, P < w i * a i) :
    P ^ card ι ≤ (card ι).factorial * ((lowRows w a P).card * ∏ i, w i) := by
  have h := Nat.pow_succ_le_ascFactorial (P+1) (card ι)
  rw [Nat.ascFactorial_eq_factorial_mul_choose, ← Nat.choose_symm_add] at h
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (h.trans (Nat.mul_le_mul_left _ (encode_le hw ha)))

/-- N/ρ ≤ m!(g/r)^m, with every denominator cleared.
For the first determinant the effective widths wᵢaᵢ need not coincide. -/
theorem lowRows_ratio {g r : ℕ} (hP : 0 < P) (hw : ∀ i, 0 < w i)
    (hlo : ∀ i, r * P < w i * a i) (hhi : ∀ i, w i * a i ≤ g * P) :
    card (∀ i, Fin (a i)) * r ^ card ι ≤
    (lowRows w a (r*P)).card * (card ι).factorial * g ^ card ι := by
  have hb := Finset.prod_le_prod (s := Finset.univ) (fun i _ => hhi i)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_pow] at hb
  have hl := lowRows_bound hw hlo
  rw [mul_pow] at hl
  have hw' : 0 < ∏ i, w i := by
    change 1 ≤ ∏ i, w i
    exact Finset.one_le_prod (fun i _ => Nat.succ_le_of_lt (hw i))
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hw' (Nat.pow_pos (n := card ι) hP))
  convert Nat.mul_le_mul hb hl using 1 <;> ring

/-- The first determinant uses uᵢ = i+1 for slots i=1,...,21,
so the side conditions follow from 22r < g. -/
theorem lowRows_first {g r : ℕ} {u : ι → ℕ} (hP : 0 < P)
    (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i)
    (hr : ∀ i, u i * r < g) (ha : ∀ i, u i * w i * a i = g * P) :
    card (∀ i, Fin (a i)) * r ^ card ι ≤
    (lowRows w a (r*P)).card * (card ι).factorial * g ^ card ι := by
  apply lowRows_ratio hP hw
  · intro i
    have h := Nat.mul_lt_mul_of_pos_right (hr i) hP
    rw [← ha i, Nat.mul_assoc, Nat.mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · intro i
    rw [← ha i, Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (hu i)

/-- The second determinant takes raw weights and g = e+1. -/
theorem lowRows_second {e : ℕ} (hP : 0 < P) (he : 0 < e)
    (hw : ∀ i, 0 < w i) (ha : ∀ i, w i * a i = (e+1)*P) :
    card (∀ i, Fin (a i)) ≤
    (lowRows w a P).card * (card ι).factorial * (e+1) ^ card ι := by
  have hlo (i : ι) : 1 * P < w i * a i := by
    rw [ha i]
    exact Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ he) hP
  simpa using lowRows_ratio hP hw hlo (fun i => (ha i).le)

#print axioms lowRows_first
#print axioms lowRows_second
end Buchi.S9
