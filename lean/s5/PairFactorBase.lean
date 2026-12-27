import Mathlib

open Finset
namespace Buchi.S5

/-- Ten unordered pairs, listed in lexicographic order. -/
def pairL : Fin 10 → Fin 5 := ![0,0,0,0,1,1,1,2,2,3]
def pairR : Fin 10 → Fin 5 := ![1,2,3,4,2,3,4,3,4,4]

theorem pair_lt : ∀ ν, pairL ν < pairR ν := by decide
theorem pair_ne (ν : Fin 10) : pairL ν ≠ pairR ν := (pair_lt ν).ne

theorem pair_all : ∀ i j : Fin 5, i ≠ j →
    ∃ ν, (pairL ν = i ∧ pairR ν = j) ∨ (pairL ν = j ∧ pairR ν = i) := by decide

def pairU (d : Fin 10 → Fin 5 → ℕ) (ν : Fin 10) : ℕ :=
  d ν (pairL ν) * d ν (pairR ν)

structure PairFactors (Y : Fin 5 → ℕ) (d : Fin 10 → Fin 5 → ℕ) : Prop where
  pos : ∀ ν i, 0 < d ν i
  outside : ∀ ν i, i ≠ pairL ν → i ≠ pairR ν → d ν i = 1
  dvd : ∀ ν i, d ν i ∣ Y i
  prod_dvd : ∀ i, (∏ ν, d ν i) ∣ Y i
  coprime : Pairwise (fun ν μ => (pairU d ν).Coprime (pairU d μ))
  upper : (∏ ν, pairU d ν) ≤ ∏ i, Y i
  lower : (∏ i, Y i) ≤ 2^6 * ∏ ν, pairU d ν

theorem PairFactors.u_pos {Y d} (h : PairFactors Y d) (ν : Fin 10) : 0 < pairU d ν :=
  Nat.mul_pos (h.pos _ _) (h.pos _ _)

/-- Rank by valuation first and then by the index to break ties. -/
theorem top_pair (v : Fin 5 → ℕ) : ∃ ν, ∀ l, l ≠ pairL ν → l ≠ pairR ν →
    v l ≤ v (pairL ν) ∧ v l ≤ v (pairR ν) := by
  let rank (i : Fin 5) := 5*v i + i.val
  obtain ⟨i,_,hi⟩ := exists_max_image univ rank univ_nonempty
  have hne : (univ.erase i).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ i)]
    decide
  obtain ⟨j,hj,hj'⟩ := exists_max_image _ rank hne
  have hij := (mem_erase.mp hj).1.symm
  have ha (l : Fin 5) : v l ≤ v i := by
    have h := hi l (mem_univ _)
    unfold rank at h
    omega
  have hb (l : Fin 5) (hl : l ≠ i) : v l ≤ v j := by
    have h := hj' l (mem_erase.mpr ⟨hl,mem_univ _⟩)
    unfold rank at h
    omega
  obtain ⟨ν,hν⟩ := pair_all i j hij
  refine ⟨ν,?_⟩
  rcases hν with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact fun l hl _ => ⟨ha l,hb l hl⟩
  · exact fun l _ hl => ⟨hb l hl,ha l⟩

theorem split_five (ν : Fin 10) (v : Fin 5 → ℕ) (d : ℕ)
    (hd : ∀ i, i ≠ pairL ν → i ≠ pairR ν → v i ≤ d) :
    v (pairL ν) + v (pairR ν) ≤ ∑ i, v i ∧
    ∑ i, v i ≤ 3*d + (v (pairL ν) + v (pairR ν)) := by
  let s := (univ.erase (pairL ν)).erase (pairR ν)
  have hr : pairR ν ∈ univ.erase (pairL ν) := mem_erase.mpr ⟨(pair_ne ν).symm,mem_univ _⟩
  have hcard : s.card = 3 := by
    rw [show s = _ from rfl,card_erase_of_mem hr,card_erase_of_mem (mem_univ _)]
    rfl
  have hs : ∑ i ∈ s, v i ≤ 3*d := by
    calc
      _ ≤ ∑ _i ∈ s, d := sum_le_sum fun i hi =>
        hd i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
      _ = _ := by rw [sum_const,hcard,smul_eq_mul]
  have he : ∑ i, v i = v (pairL ν) + (v (pairR ν) + ∑ i ∈ s, v i) := by
    rw [← add_sum_erase univ v (mem_univ (pairL ν)),← add_sum_erase _ v hr]
  omega

#print axioms top_pair
#print axioms split_five
end Buchi.S5
