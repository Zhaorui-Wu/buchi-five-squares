import ContractBox
import Bounds

/-! The two numerical specializations of §9, still before dehomogenization.
The characteristic and P need not be related for these estimates. -/
open MvPolynomial BuchiS8
namespace Buchi.S9

def reserve9 : ℕ := A / 2^32
-- 232792560 = lcm(2,...,22).
def firstG : ℕ := 232792560 * (44*A / 232792560 + 1)
def secondE : ℕ := 100 * R

theorem firstG_spec :
    44*A < firstG ∧ firstG ≤ 45*A ∧ 22*reserve9 < firstG ∧
    0 < reserve9 ∧ ∀ i : Fin 21, (i.val + 2) ∣ firstG := by decide +kernel

/-- Instantiate the side-length hypothesis with the manuscript's quotient.
Index j = 0,...,20 represents slot i = j+1. -/
theorem first_side (j : Fin 21) {v P : ℕ} (hv : v ∣ P) :
    (j.val + 2) * v * (firstG * P / ((j.val + 2) * v)) = firstG * P :=
  Nat.mul_div_cancel' (Nat.mul_dvd_mul (firstG_spec.2.2.2.2 j) hv)

theorem second_side {v P : ℕ} (hv : v ∣ P) :
    v * ((secondE+1) * P / v) = (secondE+1) * P :=
  Nat.mul_div_cancel' (Nat.dvd_mul_left_of_dvd hv _)

theorem first_cost :
    50 * (44*A) * Nat.factorial 21 * firstG^21 < R * reserve9^21 := by
  decide +kernel

theorem second_cost :
    26 * secondE * Nat.factorial 21 * (secondE+1)^21 + R < R^23 := by
  decide +kernel

variable {σ K ι J : Type*} [Field K] [Fintype σ]
    {Q C : MvPolynomial σ K} {U : J → MvPolynomial σ K} {u : J → ℕ}
    {c P : ℕ} {w : σ → ℕ} {S : Set σ}
    [Fintype ι] [DecidableEq ι] {v a f : ι → ℕ}
    [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include p

/-- In the first box a slot of raw weight vᵢ is divided using fᵢvᵢ,
with fᵢ = i+1. The row cutoff itself is in raw units. -/
theorem contract_box_first
    (hC : Prime C) (hc : IsWeightedHomogeneous w C c) (ht : C ∈ supported K S)
    (hu : ∀ i, IsWeightedHomogeneous w (U i) (u i))
    (hσ : Fintype.card σ = 45) (hι : Fintype.card ι = 21) (hcR : c < R)
    (hP : 0 < P) (hv : ∀ i, 0 < v i) (hf : ∀ i, 0 < f i ∧ f i ≤ 22)
    (ha : ∀ i, f i * v i * a i = firstG * P)
    (M : Matrix (∀ i, Fin (a i)) (∀ i, Fin (a i)) (Polynomial (MvPolynomial σ K)))
    (wt : (∀ i, Fin (a i)) → ℕ)
    (hm : ∀ i ∈ lowRows v a (reserve9*P), ∀ j k, (M i j).coeff k ∈ Ideal.span (Set.range U))
    (hD : ∀ i j k b, ((M i j).coeff k).coeff b ≠ 0 →
      Finsupp.weight w b + wt i = 44*A*P + wt j)
    (k : ℕ) (hn : ¬ C ∣ M.det.coeff k)
    (hs : Q ∈ supported K S) (he : C ∣ Q - M.det.coeff k) :
    ∃ n, Witness w S C c U u n ∧ n ≤ 2*R*P := by
  have hlo (i : ι) : reserve9 * P < v i * a i := by
    have h := Nat.mul_lt_mul_of_pos_right
      ((Nat.mul_le_mul_right _ (hf i).2).trans_lt firstG_spec.2.2.1) hP
    rw [← ha i, Nat.mul_assoc, Nat.mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have hhi (i : ι) : v i * a i ≤ firstG * P := by
    rw [← ha i, Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (hf i).1
  obtain ⟨n,hw,hb⟩ := contract_box p hC hc ht hu hP hv hlo hhi M wt hm hD k hn hs he
  rw [hσ, hι] at hb
  have hR : (45+2) * (44*A) * Nat.factorial 21 * firstG^21 ≤ R * reserve9^21 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (show 45+2 ≤ 50 by decide)))).trans first_cost.le
  refine ⟨n, hw, Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := 21) firstG_spec.2.2.2.1)⟩
  calc
    n * reserve9^21 ≤ _ := hb
    _ = (45+2)*(44*A)*Nat.factorial 21*firstG^21*P + c*reserve9^21 := by ring
    _ ≤ R*reserve9^21*P + R*P*reserve9^21 := Nat.add_le_add
        (Nat.mul_le_mul_right _ hR)
        (Nat.mul_le_mul_right _ (hcR.le.trans (Nat.le_mul_of_pos_right R hP)))
    _ = 2*R*P*reserve9^21 := by ring

#print axioms contract_box_first

/-- In the second box the division and cutoff weights coincide.
The homogeneous equation now has weight at most R*P. -/
theorem contract_box_second
    (hC : Prime C) (hc : IsWeightedHomogeneous w C c) (ht : C ∈ supported K S)
    (hu : ∀ i, IsWeightedHomogeneous w (U i) (u i))
    (hσ : Fintype.card σ = 24) (hι : Fintype.card ι = 21) (hcR : c ≤ R*P)
    (hP : 0 < P) (hv : ∀ i, 0 < v i)
    (ha : ∀ i, v i * a i = (secondE+1) * P)
    (M : Matrix (∀ i, Fin (a i)) (∀ i, Fin (a i)) (Polynomial (MvPolynomial σ K)))
    (wt : (∀ i, Fin (a i)) → ℕ)
    (hm : ∀ i ∈ lowRows v a P, ∀ j k, (M i j).coeff k ∈ Ideal.span (Set.range U))
    (hD : ∀ i j k b, ((M i j).coeff k).coeff b ≠ 0 →
      Finsupp.weight w b + wt i = secondE*P + wt j)
    (k : ℕ) (hn : ¬ C ∣ M.det.coeff k)
    (hs : Q ∈ supported K S) (he : C ∣ Q - M.det.coeff k) :
    ∃ n, Witness w S C c U u n ∧ n < R^23*P := by
  have hlo (i : ι) : 1 * P < v i * a i := by
    rw [ha i]
    exact Nat.mul_lt_mul_of_pos_right (show 1 < secondE+1 by decide +kernel) hP
  obtain ⟨n,hw,hb⟩ := contract_box p hC hc ht hu hP hv hlo
    (fun i => (ha i).le) M wt (by simpa only [one_mul] using hm) hD k hn hs he
  rw [hσ, hι, one_pow, mul_one, mul_one] at hb
  refine ⟨n,hw,?_⟩
  calc
    n ≤ _ := hb
    _ ≤ (24+2)*(secondE*P)*Nat.factorial 21*(secondE+1)^21 + R*P :=
      Nat.add_le_add_left hcR _
    _ = (26*secondE*Nat.factorial 21*(secondE+1)^21 + R)*P := by ring
    _ < R^23*P := Nat.mul_lt_mul_of_pos_right second_cost hP

#print axioms contract_box_second
end Buchi.S9
