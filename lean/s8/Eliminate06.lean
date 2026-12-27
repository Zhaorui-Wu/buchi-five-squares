import Reduce06
import VerticalReduce06
import Proofs06

open BuchiS8 MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Arithmetic.WittCoordinateVanishing.Buchi06

/-- §8. No hypothesis about a removal, contraction or power theorem. -/
theorem eliminate42
    (p : ℕ) [Fact p.Prime] (hp : BuchiS8.R < p)
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    (Q : idealMvPowerSeries K (depInProof 3 22)) (hne : Q ≠ 0)
    (hQ : Q ∈ submoduleDep p _ K 1 (BuchiS8.gamma : ℝ)) :
    ∃ G, G ≠ 0 ∧ G ∈ supported K {v : Pos | v.1.2 = 0 ∨ v.1.1.val = 2} ∧
      G ∈ idealDep p cost Q ∧ ExpCardCondition (fun i : Pos => p ^ i.1.2) G (kappa*p^21) :=
  reduce42 removeSlot supportedPower p hp K Q hne hQ

/-- §9. A vertical polynomial, order at most 41 and base exponent strictly below P. -/
theorem eliminate20
    (p : ℕ) [Fact p.Prime] (hp : BuchiS8.R ^ 22 < p)
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    (Q : idealMvPowerSeries K (depInProof 1 21)) (hn : Q ≠ 0)
    (hq : Q ∈ submoduleDep p _ K 1 ((100 * BuchiS8.R : ℕ):ℝ)) :
    ∃ G : MvPolynomial Vert K, G ≠ 0 ∧ G ∈ supported K {top 20} ∧
      G ∈ idealDep p 41 Q ∧ ∀ a ∈ G.support, a (top 20) < p^21 := by
  have h : 24 * (100 * BuchiS8.R) * Nat.factorial 20 * (100 * BuchiS8.R+1)^20 <
      BuchiS8.R ^ 22 := by decide +kernel
  exact vert_result removeSlot supportedPower p (100 * BuchiS8.R) (by decide +kernel)
    (h.trans hp) K Q hn hq

#print axioms eliminate42
#print axioms eliminate20
end Arithmetic.WittCoordinateVanishing.Buchi06
