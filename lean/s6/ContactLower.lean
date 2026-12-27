import ContactCut

open MvPolynomial
open Arithmetic.WittCoordinateVanishing.Buchi06
namespace Buchi.S6

variable {k : Type} [Field k]
variable {w : XY → ℕ} {d e : ℕ} {f g : MvPolynomial XY k}

private theorem lower_mul (hf : ∀ a ∈ f.support, d ≤ Finsupp.weight w a)
    (hg : ∀ a ∈ g.support, e ≤ Finsupp.weight w a) :
    ∀ a ∈ (f*g).support, d + e ≤ Finsupp.weight w a := by
  classical
  intro a ha
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (support_mul f g ha)
  rw [map_add]
  exact Nat.add_le_add (hf u hu) (hg v hv)

private theorem lower_pow (hf : ∀ a ∈ f.support, d ≤ Finsupp.weight w a) (n : ℕ) :
    ∀ a ∈ (f^n).support, n*d ≤ Finsupp.weight w a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact lower_mul ih hf

/-- A coordinate map preserving a lower degree on generators preserves
the same cutoff on a polynomial. Other variables may have source weight zero. -/
theorem lower_subst (u v : XY → ℕ) (E : MvPolynomial XY k →ₐ[k] MvPolynomial XY k)
    (hx : ∀ i, ∀ a ∈ (E (X i)).support, u i ≤ Finsupp.weight v a)
    (f : MvPolynomial XY k) (d : ℕ) (hf : ∀ a ∈ f.support, d ≤ Finsupp.weight u a) :
    ∀ b ∈ (E f).support, d ≤ Finsupp.weight v b := by
  have hm (a : XY →₀ ℕ) (c : k) :
      ∀ b ∈ (E (monomial a c)).support, Finsupp.weight u a ≤ Finsupp.weight v b := by
    induction a using Finsupp.induction with
    | zero => simp
    | single_add i n a _ _ ih =>
      rw [monomial_single_add, map_mul, map_pow, map_add, Finsupp.weight_single, smul_eq_mul]
      exact lower_mul (lower_pow (hx i) n) ih
  intro b hb
  rw [mem_support_iff, f.as_sum, map_sum, coeff_sum] at hb
  have he := Finset.sum_eq_zero.mt hb
  push Not at he
  obtain ⟨a,ha,h⟩ := he
  exact (hf a ha).trans (hm _ _ b (mem_support_iff.mpr h))

end Buchi.S6
