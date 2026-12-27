import RawClearing
import InverseForward
import FirstNullPaper

open Polynomial Buchi.S9 Buchi.S11
open Arithmetic.WittCoordinateVanishing Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S7
noncomputable section
variable (p : ℕ) (k : Type) [Field k] [Fact p.Prime] [CharP k p] {ι κ : Type}
local notation "𝒮" => idealMvPowerSeries k (fun _ : ι => 22)
local notation "σ₇" => (actualScale k ι p 21)
local notation "P₇" => p ^ 21
local notation "A₇" => BuchiS8.A
local notation "a₇" => S10.a

variable (x y : ι) (r : Fin 5 → ι) (ρ : κ → MvPolynomial ι ℤ)
local notation "Δ₇" => (PrimeRecursion.submoduleInProof_15 p k 22 primeK (labelledEquations p k ρ))

theorem square_product (N : Submodule k 𝒮)
    (hs : ∀ i, sqRelation x y r i ∈ Set.range ρ) :
    markProd (baseLabel p k x) (baseLabel p k y) - (∏ i, baseLabel p k (r i))^2 ∈
      scaledSpan σ₇ (SetLike.coe (Δ₇ ⊔ N)) (5*(2*P₇)) := by
  rw [markProd,← Finset.prod_pow]
  have h := product_diff σ₇ (SetLike.coe (Δ₇ ⊔ N)) Finset.univ (markLabel p k x y)
      (fun i => baseLabel p k (r i)^2) (2*P₇)
  have hd (i : Fin 5) : (σ₇ (markLabel p k x y i)).natDegree ≤ 2*P₇ :=
    (mark_degree σ₇ _ _ _ (base_degree p k x) (base_degree p k y) i).trans (by omega)
  have hy (i : Fin 5) : (σ₇ (baseLabel p k (r i)^2)).natDegree ≤ 2*P₇ := by
    rw [map_pow]
    exact natDegree_pow_le_of_le _ (base_degree p k _)
  simpa only [Finset.card_univ,Fintype.card_fin,markLabel] using
    h hd hy (fun i => mark_square p k x y r ρ N i (hs i))

theorem last_correction (N : Submodule k 𝒮)
    (hs : ∀ i, sqRelation x y r i ∈ Set.range ρ) (v : 𝒮)
    (dv : (σ₇ v).natDegree ≤ 2*A₇*P₇)
    (hv : rawDen k x y r ^ (120*a₇*P₇)*v ∈ scaledSpan σ₇ (SetLike.coe (Δ₇ ⊔ N)) (2^48*A₇*P₇)) :
    labelMap k x y (poweredPlane k p (clearingPlane k (180*a₇))) * v ∈
      scaledSpan σ₇ (SetLike.coe (Δ₇ ⊔ N)) (2^50*A₇*P₇) := by
  rw [plane_mark]
  rw [mul_comm (120*a₇), pow_mul, raw_den_power] at hv
  refine correct_power σ₇ _ _ _ _ _ ?_ ?_ dv (square_product p k x y r ρ N hs) hv
  · simpa only [Finset.card_univ,Fintype.card_fin,markProd] using
      degree_product σ₇ Finset.univ _ P₇
        (mark_degree σ₇ _ _ _ (base_degree p k x) (base_degree p k y))
  · simpa only [Finset.card_univ,Fintype.card_fin] using
      degree_product σ₇ Finset.univ (fun i => baseLabel p k (r i)) P₇ (fun i => base_degree p k _)

#print axioms last_correction
end
end Buchi.S7
