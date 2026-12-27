import WindowMassBasic

/-! Clearing a degree-B rational parameter uses exactly B factors,
apart from the optional coordinate multiplier. -/

open MvPolynomial Buchi.S2
namespace Buchi.S3.Param
noncomputable section

local notation "Poly" => MvPolynomial (Fin 2) ℤ

def recoverColumn (R S : Poly) {B : ℕ} (k : Fin 2) (i : Bool × Fin (B+1)) : Poly :=
  (if i.1 then X k else 1) * R ^ i.2.val * S ^ (B-i.2.val)

theorem recoverColumn_bound (R S : Poly) {B d : ℕ} {l : ℝ}
    (hB : 2 ≤ B) (hd : d ≤ B^3) (hR : R.totalDegree ≤ d) (hS : S.totalDegree ≤ d)
    (mR : coeffMass R ≤ Real.exp ((B:ℝ)^31*l)) (mS : coeffMass S ≤ Real.exp ((B:ℝ)^31*l))
    (k : Fin 2) (i : Bool × Fin (B+1)) :
    (recoverColumn R S k i).totalDegree ≤ B^5 ∧
    coeffMass (recoverColumn R S k i) ≤ Real.exp ((B:ℝ)^32*l) := by
  let F : Poly := if i.1 then X k else 1
  have hf : F.totalDegree ≤ 1 ∧ coeffMass F = 1 := by
    unfold F
    split
    · refine ⟨(totalDegree_X _).le,?_⟩
      rw [X,coeffMass_monomial,Int.cast_one,abs_one]
    · exact ⟨by simp,coeffMass_one _⟩
  have hi : i.2.val ≤ B := Nat.le_of_lt_succ i.2.isLt
  have hsum := Nat.add_sub_of_le hi
  constructor
  · calc
      _ ≤ (1 + i.2.val*d) + (B-i.2.val)*d := by
        refine (totalDegree_mul ..).trans (add_le_add ((totalDegree_mul ..).trans
          (add_le_add hf.1 ?_)) ?_)
        · exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hR)
        · exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hS)
      _ = 1 + B*d := by rw [Nat.add_assoc,← Nat.add_mul,hsum]
      _ ≤ 1 + B*B^3 := add_le_add le_rfl (Nat.mul_le_mul_left _ hd)
      _ = 1 + B^4 := by ring
      _ ≤ 2*B^4 := by have := Nat.pow_pos (by omega : 0 < B) (n := 4); omega
      _ ≤ B*B^4 := Nat.mul_le_mul_right _ hB
      _ = B^5 := by ring
  · let H := Real.exp ((B:ℝ)^31*l)
    have hpow (P : Poly) (h : coeffMass P ≤ H) (n : ℕ) :
        coeffMass (P^n) ≤ H^n :=
      (coeffMass_pow ..).trans (pow_le_pow_left₀ (coeffMass_nonneg _) h _)
    calc
      _ ≤ 1 * H^i.2.val * H^(B-i.2.val) := by
        refine (coeffMass_mul ..).trans (mul_le_mul ?_ (hpow S mS _) (coeffMass_nonneg _)
          (by unfold H; positivity))
        exact (coeffMass_mul ..).trans
          (mul_le_mul hf.2.le (hpow R mR _) (coeffMass_nonneg _) zero_le_one)
      _ = _ := by
        unfold H
        rw [one_mul,← pow_add,hsum,← Real.exp_nat_mul]
        congr 1
        ring

#print axioms recoverColumn_bound
end
end Buchi.S3.Param
