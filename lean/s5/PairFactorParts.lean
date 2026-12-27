import PairFactorBase

open Finset
namespace Buchi.S5
noncomputable section

variable (Y : Fin 5 → ℕ) (pick : ℕ → Fin 10)

/-- Keep a prime's entire valuation on the two selected endpoints. -/
def partExponents (ν : Fin 10) (i : Fin 5) : ℕ →₀ ℕ :=
  (Y i).factorization.filter fun p => pick p = ν ∧ (i = pairL ν ∨ i = pairR ν)

def pairPart (ν : Fin 10) (i : Fin 5) : ℕ :=
  (partExponents Y pick ν i).prod (· ^ ·)

theorem part_exponents_le (ν : Fin 10) (i : Fin 5) :
    partExponents Y pick ν i ≤ (Y i).factorization := by
  intro p
  rw [partExponents,Finsupp.filter_apply]
  split <;> simp

theorem part_dvd (ν : Fin 10) (i : Fin 5) : pairPart Y pick ν i ∣ Y i :=
  Nat.prod_pow_dvd_of_le_factorization (part_exponents_le Y pick ν i)

theorem part_value (ν : Fin 10) (i : Fin 5) (p : ℕ) :
    (pairPart Y pick ν i).factorization p =
      if pick p = ν ∧ (i = pairL ν ∨ i = pairR ν) then (Y i).factorization p else 0 := by
  rw [pairPart,Nat.factorization_prod_pow_eq_self_of_le_factorization
    (part_exponents_le Y pick ν i),partExponents,Finsupp.filter_apply]

theorem part_outside (ν : Fin 10) (i : Fin 5) (hl : i ≠ pairL ν) (hr : i ≠ pairR ν) :
    pairPart Y pick ν i = 1 := by
  have he : partExponents Y pick ν i = 0 := by
    ext p
    simp [partExponents,hl,hr]
  simp [pairPart,he]

variable (hy : ∀ i, 0 < Y i)
include hy

theorem part_pos (ν : Fin 10) (i : Fin 5) : 0 < pairPart Y pick ν i :=
  Nat.pos_of_dvd_of_pos (part_dvd Y pick ν i) (hy i)

theorem parts_prod_dvd (i : Fin 5) : (∏ ν, pairPart Y pick ν i) ∣ Y i := by
  have hn : ∀ ν ∈ (univ : Finset (Fin 10)), pairPart Y pick ν i ≠ 0 :=
    fun ν _ => (part_pos Y pick hy ν i).ne'
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hn) (hy i).ne').mp
  intro p
  rw [Nat.factorization_prod_apply hn,sum_eq_single_of_mem (pick p) (mem_univ _)]
  · rw [part_value]
    split <;> simp
  · intro ν _ hν
    simp [part_value,hν.symm]

theorem part_u_pos (ν : Fin 10) : 0 < pairU (pairPart Y pick) ν :=
  Nat.mul_pos (part_pos Y pick hy ν _) (part_pos Y pick hy ν _)

theorem part_u_value (ν : Fin 10) (p : ℕ) :
    (pairU (pairPart Y pick) ν).factorization p =
      if pick p = ν then (Y (pairL ν)).factorization p + (Y (pairR ν)).factorization p
      else 0 := by
  rw [pairU,Nat.factorization_mul (part_pos Y pick hy ν _).ne'
    (part_pos Y pick hy ν _).ne',Finsupp.add_apply]
  by_cases he : pick p = ν <;> simp [part_value,he]

theorem part_u_coprime :
    Pairwise (fun ν μ => (pairU (pairPart Y pick) ν).Coprime (pairU (pairPart Y pick) μ)) := by
  have huniq (p : ℕ) (hp : p.Prime) (ν : Fin 10) (h : p ∣ pairU (pairPart Y pick) ν) :
      pick p = ν := by
    have hv := hp.factorization_pos_of_dvd (part_u_pos Y pick hy ν).ne' h
    by_contra hne
    rw [part_u_value Y pick hy,ite_eq_right hne] at hv
    exact lt_irrefl _ hv
  intro ν μ hνμ
  apply Nat.coprime_of_dvd
  exact fun p hp hν hμ => hνμ ((huniq p hp ν hν).symm.trans (huniq p hp μ hμ))

theorem parts_value (p : ℕ) :
    (∏ ν, pairU (pairPart Y pick) ν).factorization p =
      (Y (pairL (pick p))).factorization p + (Y (pairR (pick p))).factorization p := by
  rw [Nat.factorization_prod_apply (fun ν _ => (part_u_pos Y pick hy ν).ne'),
    sum_eq_single_of_mem (pick p) (mem_univ _)]
  · rw [part_u_value Y pick hy,ite_eq_left rfl]
  · intro ν _ hν
    rw [part_u_value Y pick hy,ite_eq_right hν.symm]

#print axioms parts_prod_dvd
#print axioms part_u_coprime
#print axioms parts_value
end
end Buchi.S5
