import EndSeven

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


def flowRow (φ : Slot → MvPolynomial Slot 𝒮) (g : MvPolynomial Slot k)
    (i : Index) : 𝒮 :=
  (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (labelMap k x y)) φ (pairShift k 21 p g)).coeff i

set_option maxHeartbeats 900000 in
theorem flow_to_seven (N : Submodule k 𝒮)
    (hs : ∀ i, sqRelation x y r i ∈ Set.range ρ)
    (φ : Slot → MvPolynomial Slot 𝒮) (hf : Forward p σ₇ (rawDen k x y r) φ)
    (f : MvPolynomial XY k) (hd : ExpCardCondition (baseWeight p) f (2*A₇*P₇))
    (hn : ∀ i : Index, 2*wt p i ≤ 6*a₇*P₇ →
      flowRow p k x y φ (MvPolynomial.rename slotEquiv f) i ∈ N)
    (i : Index) (hi : 2*wt p i ≤ 6*a₇*P₇) :
    labelMap k x y (poweredPlane k p (clearingPlane k (180*a₇)) *
      (pairShift k 21 p (MvPolynomial.rename slotEquiv f)).coeff i) ∈
        scaledSpan σ₇ (SetLike.coe (Δ₇ ⊔ N)) (2^50*A₇*P₇) := by
  rw [map_mul]
  refine last_correction p k x y r ρ N hs _ ?_ ?_
  · exact (labelMap_degree k x y p _).trans
      ((pair_degree k 21 p _ _ (raw_reindex p f hd) i).trans (Nat.sub_le _ _))
  · have dp := raw_den_degree k p x y r
    have hc := hf.inverseData dp (labelMap k x y)
      (pairShift k 21 p (MvPolynomial.rename slotEquiv f))
    exact inverse_clear (s := SetLike.coe (Δ₇ ⊔ N)) hc dp (fun j hj => Submodule.mem_sup_right (hn j hj)) i hi

#print axioms flow_to_seven
end
end Buchi.S7
