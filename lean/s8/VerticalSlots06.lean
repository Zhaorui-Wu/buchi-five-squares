import Initial06
open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Arithmetic.WittCoordinateVanishing.Buchi06

abbrev Vert := elimInr (depInProof 1 21)
def seg (t : ℕ) : Set Vert := {v | v.1.2 + t ≤ 20}

theorem seg_closed (t : ℕ) : ElimInrCondition (seg t) := by
  intro v hv u _ hu
  exact (Nat.add_le_add_right hu _).trans hv

def top (t : ℕ) : Vert := ⟨(0,20-t), by change 20-t < 21; omega⟩

theorem seg_next (t : ℕ) (ht : t < 20) : seg (t+1) = seg t \ {top t} := by
  ext v
  have he : v = top t ↔ v.1.2 = 20-t := by
    constructor
    · rintro rfl; rfl
    · intro h
      exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) h)
  simp only [Set.mem_sdiff, seg, Set.mem_ofPred_eq, Set.mem_singleton_iff, he]
  omega

theorem seg_count (t : ℕ) (ht : t ≤ 20) : (seg t)ᶜ.ncard = t := by
  induction t with
  | zero =>
    have hh : seg 0 = Set.univ := Set.eq_univ_of_forall (fun x =>
      Nat.le_of_lt_succ (show x.1.2 < 21 from x.2))
    simp [hh]
  | succ t ih =>
    have he : (seg (t+1))ᶜ = insert (top t) (seg t)ᶜ := by
      rw [seg_next t (by omega)]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      tauto
    have h : top t ∈ seg t := by
      change 20-t+t ≤ 20
      omega
    rw [he, Set.ncard_insert_of_notMem (by simpa using h) (Set.toFinite _), ih (by omega)]

theorem vertWeight (p : ℕ) [Fact p.Prime] (a : Vert →₀ ℕ) :
    asIdealEqP p 1 a * (p : ℝ)^20 = (Finsupp.weight (fun v => p^v.1.2) a : ℕ) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, natDegreeBound, depInProof, Finsupp.weight_apply, Finsupp.sum,
    nsmul_eq_mul, Pi.one_apply, one_mul, Finset.sum_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  field_simp
  norm_cast

end Arithmetic.WittCoordinateVanishing.Buchi06
