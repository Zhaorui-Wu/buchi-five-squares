import PlaneMarks

open Polynomial Buchi.S9 Buchi.S11
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S7
noncomputable section

variable (p : ℕ) (k : Type) [Field k] [CharP k p] {ι κ : Type}
local notation "𝒮" => idealMvPowerSeries k (fun _ : ι => 22)
local notation "σ" => (actualScale k ι p 21)
local notation "P" => p ^ 21

def markLabel (x y : ι) (i : Fin 5) : 𝒮 := mark (baseLabel p k x) (baseLabel p k y) i
def sqRelation (x y : ι) (r : Fin 5 → ι) (i : Fin 5) : MvPolynomial ι ℤ :=
  mark (MvPolynomial.X x) (MvPolynomial.X y) i - MvPolynomial.X (r i)^2

def denBase (x y : ι) (r : Fin 5 → ι) : 𝒮 :=
  markProd (baseLabel p k x) (baseLabel p k y) * ∏ i, baseLabel p k (r i)

variable (x y : ι) (r : Fin 5 → ι)

theorem den_degree :
    (σ (denBase p k x y r)).natDegree ≤ 10*P := by
  unfold denBase markProd
  rw [map_mul]
  refine natDegree_mul_le.trans ?_
  have h := degree_product σ Finset.univ _ P (mark_degree σ _ _ _ (base_degree p k x) (base_degree p k y))
  have hr := degree_product σ Finset.univ (fun i => baseLabel p k (r i)) P (fun i => base_degree p k _)
  refine (Nat.add_le_add h hr).trans ?_
  simp only [Finset.card_univ, Fintype.card_fin]
  omega

theorem cast_mark (i : Fin 5) :
    markLabel p k x y i =
      baseMap p k (mark (MvPolynomial.X x) (MvPolynomial.X y) i) :=
  (mark_map _ _ _ _).symm

variable [Fact p.Prime] (ρ : κ → MvPolynomial ι ℤ)
local notation "Δ" => (PrimeRecursion.submoduleInProof_15 p k 22 primeK (labelledEquations p k ρ))

theorem mark_square (N : Submodule k 𝒮) (i : Fin 5)
    (h : sqRelation x y r i ∈ Set.range ρ) :
    markLabel p k x y i - baseLabel p k (r i)^2 ∈
    scaledSpan σ (SetLike.coe (Δ ⊔ N)) 0 := by
  have hv := base_equation p k ρ N h
  rw [sqRelation, map_sub, map_pow, ← cast_mark] at hv
  exact hv

end
end Buchi.S7
