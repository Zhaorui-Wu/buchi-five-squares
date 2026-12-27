import Initial06
import Transport06

open BuchiS8 MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Arithmetic.WittCoordinateVanishing.Buchi06

/-- The only external proof arguments left are removal and the supported power.
    Contraction is proved by Project 06 in Contraction06. -/
theorem reduce42 (remove : PrimeIsAlgClosedCondition_5) (power : PrimeInfiniteCondition_4)
    (p : ℕ) [Fact p.Prime] (hp : BuchiS8.R < p)
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    (Q : idealMvPowerSeries K (depInProof 3 22)) (hne : Q ≠ 0)
    (hQ : Q ∈ submoduleDep p _ K 1 (BuchiS8.gamma : ℝ)) :
    ∃ G, G ≠ 0 ∧ G ∈ supported K {v : Pos | v.1.2 = 0 ∨ v.1.1.val = 2} ∧
      G ∈ idealDep p cost Q ∧ ExpCardCondition (fun i : Pos => p ^ i.1.2) G (kappa*p^21) := by
  let w : Pos → ℕ := fun i => p ^ i.1.2
  let H (S : Support) (c : ℕ) := SupportedCondition (idealDep p c Q) (liftSet S)
  let Pow (S : Support) (c ρ b : ℕ) := ∃ R, R ≠ 0 ∧ R ∈ supported K (liftSet S) ∧
      R ∈ idealDep p c Q ^ ρ ∧ ExpCardCondition w R b
  let Out (S : Support) (c b : ℕ) := ∃ G, G ≠ 0 ∧ G ∈ supported K (liftSet S) ∧
      G ∈ idealDep p c Q ∧ ExpCardCondition w G b
  have he : liftSet (keep 42) = {v : Pos | v.1.2 = 0 ∨ v.1.1.val = 2} := by
    ext v
    exact finish (bij v)
  rw [← he]
  apply pipeline p hp H Pow Out
  · unfold H
    rw [Nat.cast_zero]
    exact initial Q hne
  · intro S y c d hs hy hd hz hv hh
    unfold H
    rw [liftDrop, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    apply remove p K 3 21 (liftSet S) (bij.symm y) Q c BuchiS8.gamma delta₀ e₀
      (liftClosed S hs) hy hQ hz.1 hz.2.1 hz.2.2 _ hh
    rw [liftCount _ d hd, factEq]
    exact hv
  · intro S c d hs hd hz hh
    obtain ⟨ρ, G, hr, hn, hS, hj, hw⟩ := power p K 3 21 (liftSet S) Q c
      BuchiS8.gamma delta₁ e₁ (liftClosed S hs) hQ hz.1 hz.2.1 hz.2.2 hh
    refine ⟨ρ, hr, G, hn, hS, ?_, ?_⟩
    · rwa [Nat.cast_add]
    · rw [liftCount _ d hd, factEq] at hw
      exact raw hw
  · rintro S c ρ b hr ⟨G, hn, hS, hj, hw⟩
    have hcard : Fintype.card Pos = 3 * 22 := by
      rw [Fintype.card_congr bij, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hc := contraction p Pos K w (liftSet S) (idealDep p c Q) G ρ b hr hn hS hj hw
    rwa [hcard] at hc

#print axioms reduce42
end Arithmetic.WittCoordinateVanishing.Buchi06
