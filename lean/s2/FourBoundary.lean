import FourOmit

open Real
namespace Buchi.S2
noncomputable section

/-- The orientation of the four retained indices when p is omitted. -/
def omitRow (p : Fin 5) : FourKind :=
  if p = 0 ∨ p = 4 then .consecutive else if p = 2 then .symmetric else .asymmetric

def origin (p : Fin 5) (t : ℚ) : ℚ := if p.val < 2 then t+4 else t
def step (p : Fin 5) : ℚ := if p.val < 2 then -1 else 1

private theorem retained_index (p : Fin 5) (t : ℚ) (n : ℕ)
    (h : n = 0 ∨ n = 1 ∨ n = (omitRow p).j ∨ n = (omitRow p).last) :
    ∃ i : Fin 5, i ≠ p ∧ origin p t + n*step p = t+i.val := by
  have hn : n ≤ 4 ∧ (if p.val < 2 then 4-n else n) ≠ p.val := by
    rcases h with rfl|rfl|rfl|rfl <;> fin_cases p <;> decide +kernel
  split_ifs at hn with hp
  · refine ⟨⟨4-n, by omega⟩, fun e => hn.2 (congrArg Fin.val e), ?_⟩
    simp only [origin, step, ite_eq_left hp, Nat.cast_sub hn.1]
    norm_num
    ring
  · refine ⟨⟨n, by omega⟩, fun e => hn.2 (congrArg Fin.val e), ?_⟩
    simp [origin, step, hp]

/-- The rational abscissa depends only on the squares. -/
def boundaryX (p : Fin 5) (t : ℚ) : ℚ :=
  let r := omitRow p
  r.k * origin p t / (origin p t + r.last*step p)

def boundaryHeight (p : Fin 5) (t : ℚ) : ℝ :=
  let r := omitRow p
  let x := boundaryX p t
  fourHeight x.num x.den r.c r.e

/-- At every omission leaving a single square class, division by the
    last square gives a rational quartet of nonzero common difference. -/
theorem four_omission_gap (t : ℚ) (p : Fin 5)
    (h : ∀ i j : Fin 5, i ≠ p → j ≠ p → ∃ q : ℚ, t+i.val = (t+j.val)*q^2) :
    log 3 ≤ boundaryHeight p t := by
  let r := omitRow p
  let T := origin p t
  let s := step p
  let L := T + r.last*s
  have hs : s ≠ 0 := by unfold s step; split <;> norm_num
  obtain ⟨l,hl,el⟩ := retained_index p t r.last (.inr (.inr (.inr rfl)))
  have hf (n : ℕ) (hn : n = 0 ∨ n = 1 ∨ n = r.j) :
      ∃ q : ℚ, T+n*s = L*q^2 := by
    obtain ⟨i,hi,ei⟩ := retained_index p t n (by tauto)
    obtain ⟨q,hq⟩ := h i l hi hl
    exact ⟨q, ei.trans (hq.trans (by rw [← el]))⟩
  obtain ⟨a,ha⟩ := hf 0 (by simp)
  obtain ⟨u,hu⟩ := hf 1 (by simp)
  obtain ⟨v,hv⟩ := hf r.j (by simp)
  norm_num only [Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, one_mul] at ha hu
  have hl0 : L ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at ha hu
    exact hs (by linarith)
  have hu' : u^2 = a^2 + s/L := by field_simp; linarith
  have hv' : v^2 = a^2 + r.j*(s/L) := by field_simp; linarith
  have hb' : (1:ℚ)^2 = a^2 + r.last*(s/L) := by
    have he : L = T + r.last*s := rfl
    field_simp
    linarith
  have hx : boundaryX p t = r.x a 1 := by
    change (r.k:ℚ) * T / L = r.k*(a/1)^2
    rw [ha, div_one]
    field_simp
  change log 3 ≤ fourHeight (boundaryX p t).num (boundaryX p t).den r.c r.e
  rw [hx]
  exact four_height_gap r a u v 1 _ hu' hv' hb' (div_ne_zero hs hl0)

theorem four_boundary_gap (t : ℚ) (f : Fin 5 → Bool)
    (hs : ∀ i j, f i = f j → ∃ q : ℚ, t+i.val = (t+j.val)*q^2) :
    ∃ p : Fin 5, log 3 ≤ boundaryHeight p t := by
  obtain ⟨p,hp⟩ := four_omit t f hs
  exact ⟨p, four_omission_gap t p hp⟩

#print axioms four_boundary_gap

/-- The height relation is needed only for omissions actually leaving
    four rationally proportional roots, not all five projections. -/
theorem four_boundary_exclude (t : ℚ) (f : Fin 5 → Bool)
    (hs : ∀ i j, f i = f j → ∃ q : ℚ, t+i.val = (t+j.val)*q^2)
    (hr : ∀ p : Fin 5,
      (∀ i j : Fin 5, i ≠ p → j ≠ p → ∃ q : ℚ, t+i.val = (t+j.val)*q^2) →
      ∃ d n : ℤ, 0 < d ∧ |n| ≤ d ∧
      (d:ℝ)^2 * boundaryHeight p t =
        (n:ℝ)^2 * fourHeight (omitRow p).k 1 (omitRow p).c (omitRow p).e) :
    False := by
  obtain ⟨p,hp⟩ := four_omit t f hs
  obtain ⟨d,n,hd,hn,he⟩ := hr p hp
  have hn' : (n:ℝ)^2 ≤ (d:ℝ)^2 := by
    exact_mod_cast sq_le_sq.mpr (hn.trans (le_abs_self d))
  have hle := le_of_mul_le_mul_left
    (he.trans_le (mul_le_mul_of_nonneg_right hn' (omitRow p).reference.1))
    (by positivity : (0:ℝ) < (d:ℝ)^2)
  exact (four_omission_gap t p hp).not_gt (hle.trans_lt (omitRow p).reference.2)

#print axioms four_boundary_exclude
end
end Buchi.S2
