import InverseBase
import Triangular

open Polynomial Buchi.S9
namespace Buchi.S7
noncomputable section

def raw (p : ℕ) : Index →+ ℕ := Finsupp.weight (rawWt p)

theorem charge_eq (p : ℕ) (i : Index) : charge p i = wt p i := by
  simp [charge, Finsupp.weight_eq_sum, wt, mul_comm]

theorem raw_le (p : ℕ) (i : Index) : raw p i ≤ wt p i := by
  rw [wt, raw, Finsupp.weight_eq_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [smul_eq_mul, mul_comm]
  apply Nat.mul_le_mul_right
  unfold rawWt cost
  split <;> omega

theorem q_le (p : ℕ) (i : Index) : q p i ≤ 23 * raw p i := by
  rw [q, raw, Finsupp.weight_eq_sum, Finsupp.weight_eq_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [smul_eq_mul, smul_eq_mul, mul_left_comm 23, aux]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  split <;> omega

variable {S : Type} [CommRing S]

/-- The finite triangular identity. Only rows of smaller auxiliary
order and at most the specified charge can occur off the diagonal. -/
structure InverseData (p : ℕ) (σ : S →+* S[X]) (pi0 : S) (D H : Index → S) where
  diag : Index → S
  low : Index → Finset Index
  coeff : Index → Index → S
  complement : ∀ i, ∃ u : S, u * diag i = pi0 ^ raw p i ∧
    (σ u).natDegree ≤ 10 * raw p i
  off : ∀ i, ∀ j ∈ low i, charge p j ≤ charge p i ∧ q p j < q p i ∧
    (σ (coeff i j)).natDegree ≤ 1010 * (q p i - q p j)
  row : ∀ i, pi0 ^ q p i * diag i * D i +
    ∑ j ∈ low i, coeff i j * (pi0 ^ q p j * diag j * D j) = pi0 ^ q p i * H i

variable {p : ℕ} {σ : S →+* S[X]} {pi0 : S} {D H : Index → S} {s : Set S}

private theorem paid_scaled {x : S} {e : ℕ}
    (hx : x ∈ Witt.paid σ s e) : x ∈ scaledSpan σ s e := by
  unfold Witt.paid at hx
  induction hx using AddSubgroup.closure_induction with
  | zero => exact zero_mem _
  | add _ _ _ _ ha hb => exact add_mem ha hb
  | neg x _ ha =>
    have h : (σ (-1)).natDegree ≤ 0 := by simp
    simpa using scaled_mul h ha
  | mem x hx => exact AddSubmonoid.subset_closure hx

/-- Restrict the recurrence to a charge cutoff before applying finite
triangular inversion: no claim on the high-cost rows of H is needed. -/
private theorem inverse_paid (h : InverseData p σ pi0 D H)
    (hp : (σ pi0).natDegree ≤ 10) {n : ℕ}
    (hh : ∀ i : Index, 2 * wt p i ≤ n → H i ∈ s) (i : Index) (hi : 2 * wt p i ≤ n) :
    pi0 ^ q p i * h.diag i * D i ∈ Witt.paid σ s (1010 * q p i) := by
  let J := {j : Index // 2 * wt p j ≤ n}
  let inj (k : J) : (h.low k.val) ↪ J := {
    toFun := fun j => ⟨j.val, by
      have ht := (h.off k.val j.val j.property).1
      rw [charge_eq, charge_eq] at ht
      exact (Nat.mul_le_mul_left 2 ht).trans k.property⟩
    inj' := fun _ _ e => Subtype.ext (congrArg (fun t : J => t.val) e) }
  refine Witt.triangular σ s (fun k : J => q p k.val)
    (fun k => (h.low k.val).attach.map (inj k)) (fun k => H k.val)
    (fun k => pi0 ^ q p k.val * h.diag k.val * D k.val)
    pi0 (fun k j => h.coeff k.val j.val) hp (fun k => hh k.val k.property) ?_ ?_ ⟨i,hi⟩
  · intro k j hj
    obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hj
    exact (h.off k.val l.val l.property).2
  · intro k
    rw [Finset.sum_map]
    refine Eq.trans (congrArg (pi0 ^ q p k.val * h.diag k.val * D k.val + ·) ?_)
      (h.row k.val)
    exact Finset.sum_attach (h.low k.val)
      (fun j => h.coeff k.val j * (pi0 ^ q p j * h.diag j * D j))

local notation "a₇" => Buchi.S10.a
local notation "A₇" => BuchiS8.A

/-- Clear the entire low-charge family by a single power. The bound is
on the multipliers in the actual §9 span, not on ideal membership. -/
theorem inverse_clear (h : InverseData p σ pi0 D H) (hp : (σ pi0).natDegree ≤ 10)
    (hh : ∀ i : Index, 2 * wt p i ≤ 6*a₇*p^21 → H i ∈ s)
    (i : Index) (hi : 2 * wt p i ≤ 6*a₇*p^21) :
    pi0 ^ (120*a₇*p^21) * D i ∈ scaledSpan σ s (2^48*A₇*p^21) := by
  have he := inverse_paid h hp hh i hi
  obtain ⟨u,hu,du⟩ := h.complement i
  have hr := raw_le p i
  have hq := q_le p i
  have ha : 71000*a₇*p^21 ≤ 2^48*A₇*p^21 :=
    Nat.mul_le_mul_right _ (by decide +kernel)
  let r := 120*a₇*p^21 - (raw p i + q p i)
  rw [mul_assoc 6] at hi
  rw [mul_assoc 71000] at ha
  have er : r + (raw p i + q p i) = 120*a₇*p^21 := by
    unfold r
    rw [mul_assoc 120]
    omega
  have eq : pi0 ^ (120*a₇*p^21) * D i =
      (pi0 ^ r * u) * (pi0 ^ q p i * h.diag i * D i) := by
    rw [← er, pow_add, pow_add, ← hu]
    ac_rfl
  rw [eq]
  apply paid_scaled
  refine Witt.extend σ s ?_ he
  rw [map_mul, map_pow]
  refine (Nat.add_le_add_right (natDegree_mul_le.trans
    (Nat.add_le_add (natDegree_pow_le_of_le _ hp) du)) _).trans ?_
  rw [mul_assoc 120] at er
  omega

#print axioms inverse_clear
end
end Buchi.S7
