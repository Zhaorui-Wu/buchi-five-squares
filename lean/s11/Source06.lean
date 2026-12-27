import NumericalBound

/- Numerical definitions from the Project 06 source snapshot at
91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14. Bodies unchanged, in a local
namespace; this does NOT import the arithmetic prime-vanishing theorem. -/
namespace Buchi.S11.Source06
namespace E.WidthExponentTheory
-- P/ResidueGeometry/PrimeErrorTerms/PrimesErr.lean : 66
def maxInProof_2 (M n : ℕ) : ℕ := max (max n 10) M
-- P/ResidueGeometry/ResidueBoundAssembly/DisjointUnion.lean : 15
def maxInProof_5 (n : ℕ) : ℕ := 84 * n + 94 + maxInProof_2 2000 n
end E.WidthExponentTheory

namespace RationalAbc
-- P/AbcPolynomialMethod/AbcOverRationals/TripleLogb.lean : 7, 10-11
def towerConstantsSize_2 (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def arithmeticInProof_16 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2
end RationalAbc

-- P/AbcPolynomialMethod/TowerConstants/DepthCondition.lean : 6-13
def sqrtLog (b : ℕ) : ℕ := 2 * Nat.sqrt (Nat.log 2 (6 * b) + 1) + 3
def logSqrtLog (c n E : ℕ) : ℕ := 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * sqrtLog (c * n) ^ 2) *
  (128 * n ^ 3 * sqrtLog (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n)
def constantFamilyComparisonConstant_2 (L : ℕ → ℕ → ℕ) (c n E k : ℕ) : ℕ := L n ((k + 1) * logSqrtLog c n E ^ 2)
def arithmeticInProof_27 (s k : ℕ) : ℕ := (2 * k + 2) ^ (4 * s + 12)
def towerConstantsSize_3 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a) n (arithmeticInProof_27 s k) (RationalAbc.towerConstantsSize_2 a s n k) + 1) * RationalAbc.towerConstantsSize_2 a s n k
def towerConstantsSize (L : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := RationalAbc.arithmeticInProof_16 (towerConstantsSize_3 (constantFamilyComparisonConstant_2 L))
-- P/AbcPolynomialMethod/TowerConstants/AbcStatementTowerCondition.lean : 5
def arithmeticInProof_7 (n m : ℕ) : ℕ := ((100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2)) ^ (E.WidthExponentTheory.maxInProof_5 n * 530)

open Buchi.S11.Numeric

theorem specialize (k : ℕ) :
    towerConstantsSize arithmeticInProof_7 a 3 n k = F k := by
  have hmul : (2*3+3)*((4*3+2)*a) = c' := by
    rw [← Nat.mul_assoc]
    rfl
  have hx : E.WidthExponentTheory.maxInProof_5 n * 530 = tailExp := by decide +kernel
  simp only [towerConstantsSize,RationalAbc.arithmeticInProof_16,towerConstantsSize_3,
    constantFamilyComparisonConstant_2,arithmeticInProof_27,RationalAbc.towerConstantsSize_2,
    arithmeticInProof_7,hx,hmul,logSqrtLog,sqrtLog,F,depthThree,Z,coeff,exponent,
    v,d,len,Nat.log2_eq_log_two]

theorem source_height {H : ℝ} (h : tower216 ≤ H) :
    (towerConstantsSize arithmeticInProof_7 a 3 n primeK : ℝ) < Real.log H := by
  rw [specialize]
  exact large_height h

#print axioms source_height
end Buchi.S11.Source06
