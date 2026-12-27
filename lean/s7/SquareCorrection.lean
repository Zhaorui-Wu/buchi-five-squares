import RestoreMoment
import Constants

open Polynomial Buchi.S9 Buchi.S11
namespace Buchi.S7
noncomputable section
variable {S : Type} [CommRing S] (σ : S →+* S[X]) (s : Set S)

private theorem repeat_diff {x y : S} (d r : ℕ)
    (hx : (σ x).natDegree ≤ d) (hy : (σ y).natDegree ≤ d)
    (h : x-y ∈ scaledSpan σ s r) (n : ℕ) :
    x^n-y^n ∈ scaledSpan σ s (n*d+r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1)-y^(n+1) = x*(x^n-y^n)+y^n*(x-y) by ring]
    refine add_mem (scaled_mono (by rw [Nat.succ_mul]; omega) (scaled_mul hx ih)) ?_
    have dy : (σ (y^n)).natDegree ≤ n*d := by rw [map_pow]; exact natDegree_pow_le_of_le _ hy
    exact scaled_mono (by rw [Nat.succ_mul]; omega) (scaled_mul dy h)

theorem product_diff {ι : Type} (I : Finset ι) (x y : ι → S) (d : ℕ)
    (hx : ∀ i, (σ (x i)).natDegree ≤ d) (hy : ∀ i, (σ (y i)).natDegree ≤ d)
    (h : ∀ i, x i-y i ∈ scaledSpan σ s 0) :
    (∏ i ∈ I, x i) - (∏ i ∈ I, y i) ∈ scaledSpan σ s (I.card*d) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul,
      show x a * (∏ i ∈ I, x i) - y a * (∏ i ∈ I, y i) =
        x a * ((∏ i ∈ I, x i) - (∏ i ∈ I, y i)) + (∏ i ∈ I, y i) * (x a - y a) by ring]
    have dy : (σ (∏ i ∈ I, y i)).natDegree ≤ I.card*d := by
      rw [map_prod]
      refine (natDegree_prod_le _ _).trans ?_
      simpa using Finset.sum_le_sum (s:=I) (fun i _ => hy i)
    exact add_mem (scaled_mono (by omega) (scaled_mul (hx _) ih))
      (scaled_mono (by omega) (scaled_mul dy (h a)))

theorem degree_product {ι : Type} (I : Finset ι) (x : ι → S) (d : ℕ)
    (h : ∀ i, (σ (x i)).natDegree ≤ d) :
    (σ (∏ i ∈ I, x i)).natDegree ≤ I.card*d := by
  rw [map_prod]
  refine (natDegree_prod_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s:=I) (fun i _ => h i)

local notation "a₀" => S10.a
local notation "A₀" => BuchiS8.A

theorem correct_power (M Y : S) (P : ℕ) (v : S)
    (dM : (σ M).natDegree ≤ 5*P) (dY : (σ Y).natDegree ≤ 5*P)
    (dv : (σ v).natDegree ≤ 2*A₀*P)
    (h : M-Y^2 ∈ scaledSpan σ s (5*(2*P)))
    (hv : (M*Y)^(120*a₀)*v ∈ scaledSpan σ s (2^48*A₀*P)) :
    M^(180*a₀)*v ∈ scaledSpan σ s (2^50*A₀*P) := by
  have dy : (σ (Y^2)).natDegree ≤ 10*P := by
    rw [map_pow]
    exact (natDegree_pow_le_of_le _ dY).trans (by omega)
  have q := repeat_diff σ s (10*P) _ (dM.trans (by omega)) dy h (60*a₀)
  have dm : (σ (M^(120*a₀)*v)).natDegree ≤ 120*a₀*(5*P)+2*A₀*P := by
    rw [map_mul,map_pow]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le _ dM) dv)
  have he : M^(180*a₀)*v = M^(120*a₀)*v*(M^(60*a₀)-(Y^2)^(60*a₀))+(M*Y)^(120*a₀)*v := by
    rw [← pow_mul, mul_pow,show 2*(60*a₀) = 120*a₀ by ring,
      show 180*a₀ = 120*a₀+60*a₀ by ring,pow_add]
    ring
  rw [he]
  refine add_mem (scaled_mono ?_ (scaled_mul dm q)) (scaled_mono ?_ hv)
  · simp only [← Nat.mul_assoc, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  · exact Nat.mul_le_mul_right _ (by decide +kernel)

#print axioms correct_power

end
end Buchi.S7
