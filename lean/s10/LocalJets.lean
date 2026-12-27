import Mathlib

open MvPolynomial
open scoped Pointwise
namespace Buchi.S10

variable {ι k : Type} [Field k] (c : ι → ℕ)
    (e : MvPolynomial ι k ≃ₐ[k] MvPolynomial ι k)

/-- The weighted order ideal in the polynomial coordinates given by e. -/
def jetIdeal (d : ℕ) : Ideal (MvPolynomial ι k) where
  carrier := {x | ∀ u ∈ (e x).support, d ≤ Finsupp.weight c u}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro x y hx hy u hu
    rw [map_add] at hu
    exact (Finset.mem_union.mp (support_add hu)).elim (hx u) (hy u)
  smul_mem' := by
    classical
    intro x y hy u hu
    rw [smul_eq_mul,map_mul] at hu
    obtain ⟨a,_,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
    rw [map_add]
    exact (hy b hb).trans (Nat.le_add_left _ _)

variable {c e} {d s : ℕ} {x y : MvPolynomial ι k}

theorem jet_mem_iff : x ∈ jetIdeal c e d ↔
    ∀ u ∈ (e x).support, d ≤ Finsupp.weight c u := Iff.rfl

theorem jet_zero (c : ι → ℕ) (e : MvPolynomial ι k ≃ₐ[k] MvPolynomial ι k) :
    jetIdeal c e 0 = ⊤ :=
  top_unique fun _ _ => jet_mem_iff.mpr fun _ _ => Nat.zero_le _

theorem jet_mul (hx : x ∈ jetIdeal c e d) (hy : y ∈ jetIdeal c e s) :
    x*y ∈ jetIdeal c e (d+s) := by
  classical
  rw [jet_mem_iff,map_mul]
  intro u hu
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
  rw [map_add]
  exact Nat.add_le_add (jet_mem_iff.mp hx a ha) (jet_mem_iff.mp hy b hb)

/-- A nonconstant monomial has weight at least one, so the exponent d
    already suffices for nilpotence modulo jets of order d. -/
theorem jet_pow (hc : ∀ i, 0 < c i) (hx : constantCoeff (e x) = 0) (d : ℕ) :
    x^d ∈ jetIdeal c e d := by
  have hx₁ : x ∈ jetIdeal c e 1 := by
    apply jet_mem_iff.mpr
    intro u hu
    have hn : u ≠ 0 := by
      rintro rfl
      exact mem_support_iff.mp hu hx
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hn
    exact (hc i).trans_le (Finsupp.le_weight_of_ne_zero' c (Finsupp.mem_support_iff.mp hi))
  induction d with
  | zero => simp [jet_zero]
  | succ d hd =>
    rw [pow_succ]
    exact jet_mul hd hx₁

theorem jet_nil (hc : ∀ i, 0 < c i) (hx : constantCoeff (e x) = 0) (d : ℕ) :
    ∃ n : ℕ, x^n ∈ jetIdeal c e d :=
  ⟨d,jet_pow hc hx d⟩

#print axioms jet_mul
#print axioms jet_nil
end Buchi.S10
