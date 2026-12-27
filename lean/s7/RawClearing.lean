import MarkRows

open Polynomial Buchi.S9 Buchi.S11
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S7
noncomputable section

variable (k : Type) [Field k] {ι : Type}
local notation "𝒮" => idealMvPowerSeries k (fun _ : ι => 22)

def rootSlot (x : ι) : 𝒮 := MvPolynomial.X ⟨(x,0),Nat.zero_lt_succ 21⟩
def rawDen (x y : ι) (r : Fin 5 → ι) : 𝒮 :=
  markProd (rootSlot k x) (rootSlot k y) * ∏ i, rootSlot k (r i)

variable (p : ℕ) (x y : ι) (r : Fin 5 → ι)
local notation "σ" => (actualScale k ι p 21)

theorem raw_degree : (σ (rootSlot k x)).natDegree ≤ 1 := by
  rw [rootSlot, actualScale_X (K := k) (ι := ι) p 21 ⟨(x,0),Nat.zero_lt_succ 21⟩]
  exact natDegree_mul_le.trans (by simp)

theorem raw_den_degree : (σ (rawDen k x y r)).natDegree ≤ 10 := by
  unfold rawDen markProd
  rw [map_mul]
  have h := degree_product σ Finset.univ _ 1 (mark_degree σ _ _ _ (raw_degree k p x) (raw_degree k p y))
  have hr := degree_product σ Finset.univ (fun i => rootSlot k (r i)) 1 (fun i => raw_degree k p _)
  exact natDegree_mul_le.trans ((Nat.add_le_add h hr).trans (by simp))

variable [Fact p.Prime] [CharP k p]

theorem raw_den_power :
    (rawDen k x y r)^(p^21) = denBase p k x y r := by
  let F := iterateFrobenius 𝒮 p 21
  have hf (i : ι) : F (rootSlot k i) = baseLabel p k i := (base_label p k i).symm
  change F (rawDen k x y r) = _
  simp only [rawDen,denBase,map_mul,markProd_map,map_prod,hf]

omit [Fact p.Prime] in
theorem plane_mark (n : ℕ) :
    labelMap k x y (poweredPlane k p (clearingPlane k n)) =
      (markProd (baseLabel p k x) (baseLabel p k y))^n := by
  have ex := (labelMap_x k x y p).trans (base_label p k x).symm
  have ey := (labelMap_y k x y p).trans (base_label p k y).symm
  rw [clearingPlane,map_pow,map_pow,markProd_map,markProd_map,ex,ey]

#print axioms raw_den_power
theorem clearing_nonzero {κ : Type} (ρ : κ → MvPolynomial ι ℤ) (z : ι → ℤ)
    (hρ : ∀ i, MvPolynomial.eval z (ρ i) = 0)
    (hs : ∀ i, sqRelation x y r i ∈ Set.range ρ)
    (hp : ¬ (p:ℤ) ∣ ∏ i, z (r i)) (n : ℕ) :
    ev k (fun _ : ι => 22) (wittVector_2 p k z)
      (labelMap k x y (poweredPlane k p (clearingPlane k n))) ≠ 0 := by
  rw [plane_mark, map_pow, markProd, map_prod]
  refine pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr ?_)
  intro i _
  have hz : (z (r i) : k) ≠ 0 := fun h =>
    hp (dvd_trans ((CharP.intCast_eq_zero_iff k p _).mp h)
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  obtain ⟨j,hj⟩ := hs i
  have h := discrepancy_vanish p k 22 primeK z ρ hρ _ (equation_base p k ρ j)
  change ev k (fun _ : ι => 22) (wittVector_2 p k z) (baseMap p k (ρ j)) = 0 at h
  rw [hj,sqRelation,map_sub,map_sub,sub_eq_zero,← cast_mark] at h
  rw [map_pow,map_pow] at h
  apply ne_of_eq_of_ne h
  exact pow_ne_zero _ ((base_eval p k z (r i)).trans_ne (pow_ne_zero _ hz))

#print axioms clearing_nonzero

end
end Buchi.S7
