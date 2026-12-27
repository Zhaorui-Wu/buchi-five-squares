import BaseFacts
import GoodPrime

open Polynomial
open Arithmetic.WittCoordinateVanishing
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Buchi.S9
open Buchi.S10
namespace Buchi.S11
noncomputable section

local notation "A₉" => BuchiS8.A
local notation "R₉" => BuchiS8.R
local notation "κ₈" => BuchiS8.kappa
local notation "λ₈" => BuchiS8.cost
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "P₉" => p ^ 21

local notation "D₁" => Buchi.S10.degreeCap



open PrimeRecursion
variable {ι κ : Type} (labels : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (pairs : Fin 10 → MvPolynomial ι ℤ) (b : ℕ)
    (x y t u : ι) (v w : ℕ → ι) (weights : ι → ℝ) (γ : ℕ → ℝ)
local notation "𝒮" => idealMvPowerSeries k (fun _ : ι => 22)
local notation "φ₀" => (labelMap k x y)
local notation "b₀" => (AlgHom.toRingHom (ev k (fun _ : ι => 22) (wittVector_2 p k labels)))
local notation "point" => (RingHom.comp b₀ (RingHom.comp φ₀ (poweredPlane k p)))
local notation "scaleJ" => (16 * (M₁ : ℝ))
local notation "rowsP" => (paperRows pairs t x y (decide (labels x * labels y < 0)))
local notation "UH" => (labelledRows p k rowsP (paperPowers b))
local notation "nr" => (labelledEquations p k ρ)
local notation "mNull" => (PrimeRecursion.null p k 22 primeK nr (fun i => weights i / scaleJ) γ UH)
local notation "sp" => (SetLike.coe (PrimeRecursion.submoduleInProof_15 p k 22 primeK nr ⊔ mNull 1))

/- Actual two-coordinate map, integer shift and moment equations, signed
divisors and all ten positions. No separate point comparison is required. -/
set_option maxHeartbeats 3200000 in
theorem paper_nonzero [IsAlgClosed k] (hprime : primeK < p)
    (hρ : ∀ i, MvPolynomial.eval labels (ρ i) = 0)
    (hweights : ∀ i, weights i ≤ 4 * (M₁ : ℝ))
    (hpos : ∀ i, 0 ≤ weights i) (hx : weights x ≤ 2) (hy : weights y ≤ 2)
    (axis : 1 ≤ weights x ∨ 1 ≤ weights y)
    (shift : ℤ)
    (hT : MvPolynomial.X x - (shift : MvPolynomial ι ℤ) - MvPolynomial.X t ∈ Set.range ρ)
    (hV : ∀ j ≤ 2*D₁, MvPolynomial.X (v j) -
        (MvPolynomial.X u * MvPolynomial.X y ^ j + MvPolynomial.X t * MvPolynomial.X (w j))
        ∈ Set.range ρ)
    (roots : ℤ) (hgood : ¬ (p:ℤ) ∣ labels x * labels y * labels t *
      (Matrix.of (fun r j : Fin (D₁+1) => labels (v (r.val+j.val)))).det * roots)
    (c : ℝ) (hc : 0 ≤ c)
    (wv : ∀ j ≤ 2*D₁, weights (v j) ≤ weights t-2*c)
    (hγ₂ : γ 1 = ((N₀ : ℝ)*(weights t-c)+4*(R₉:ℝ)^2) / scaleJ)
    (hγ₃ : γ 2 = (lastK*(weights x + weights y)-1) / scaleJ)
    (f : MvPolynomial XY k) (hn : f ≠ 0)
    (hd : ExpCardCondition (baseWeight p) f (2*A₉*P₉))
    (he : ExpCardCondition (energy p) f (43*A₉*P₉/27))
    (he₂ : ∀ u ∈ (MvPolynomial.rename slotEquiv f).support,
      1000*27*Finsupp.weight (secondEnergy p) u ≤ 824*43*A₉*P₉)
    (U : k[X][X]) (hu : point U ≠ 0)
    (du : ∀ i ∈ U.support, (U.coeff i).natDegree + i < 2^50*A₉)
    (h7 : ∀ i : Increments 21 →₀ ℕ, 2 * wt p i ≤ 6*S10.a*P₉ →
      φ₀ (poweredPlane k p U *
        (pairShift k 21 p (MvPolynomial.rename slotEquiv f)).coeff i) ∈
        scaledSpan (actualScale k ι p 21) sp (2^50*A₉*P₉)) :
    ∃ z ∈ mNull 3, b₀ z ≠ 0 := by
  obtain ⟨bx, by', bt, hdet⟩ :=
    good_prime p k (labels x) (labels y) (labels t) roots
      (Matrix.of (fun r j : Fin (D₁+1) => labels (v (r.val+j.val)))) hgood
  have ex : φ₀ (poweredPlane k p (C X)) = baseLabel p k x :=
    (labelMap_x k x y p).trans (base_label p k x).symm
  have ey : φ₀ (poweredPlane k p X) = baseLabel p k y :=
    (labelMap_y k x y p).trans (base_label p k y).symm
  have es : φ₀ (poweredPlane k p (C (X - C (shift:k)))) =
      baseLabel p k x - (shift:𝒮) := by
    rw [map_sub,map_sub,map_sub,ex,labelMap_const,map_intCast]
  have ee (a : ι) : b₀ (baseLabel p k a) = (labels a:k)^P₉ := base_eval p k labels a
  have hi : point (C (X - C (shift:k))) ≠ 0 := by
    change b₀ (φ₀ (poweredPlane k p (C (X - C (shift:k))))) ≠ 0
    have ht : labels x - shift = labels t := by
      obtain ⟨i,hi⟩ := hT
      have hr := hρ i
      rw [hi] at hr
      simpa only [map_sub,map_intCast,Int.cast_id,MvPolynomial.eval_X,sub_eq_zero] using hr
    rw [es,map_sub,ee,map_intCast]
    have hf : (shift : k) ^ P₉ = (shift:k) := by
      have h := map_intCast (iterateFrobenius k p 21) shift
      exact h
    rw [← hf]
    change (iterateFrobenius k p 21) (labels x:k) -
      (iterateFrobenius k p 21) (shift:k) ≠ 0
    rw [← map_sub, ← Int.cast_sub, ht]
    change (labels t:k)^P₉ ≠ 0
    exact pow_ne_zero _ bt
  have exw := base_cost p k weights x (hpos x)
  have eyw := base_cost p k weights y (hpos y)
  refine labelled_nonzero p labels ρ rowsP (paperPowers b) weights γ hprime hρ
    hweights f hn hd he he₂ φ₀ sp (labelMap_degree k x y p) point U hu du h7
    (shift:k) hi (baseLabel p k u) (baseLabel p k t) (fun j => baseLabel p k (v j))
    (fun j => baseLabel p k (w j)) (labelMap_const k x y p)
    (fun j _ => base_degree p k _) (fun j _ => base_degree p k _)
    (base_degree p k _) (base_degree p k _) ?_ ?_ ?_ (weights t) c hc
    ?_ ?_ ?_ (fun _ h => h) ?_ ?_ ?_ (fun _ h => h) hγ₂ ?_ ?_ ?_
  · intro j hj
    have h := base_equation p k ρ (mNull 1) (hV j hj)
    rw [map_sub,map_add,map_mul,map_pow,map_mul] at h
    rw [ey]
    exact h
  · have h := base_equation p k ρ (mNull 1) hT
    rw [map_sub,map_sub,map_intCast] at h
    rw [es]
    exact h
  · simp only [ee]
    exact hdet
  · rwa [ex,exw]
  · rwa [ey,eyw]
  · intro j hj
    rw [base_cost p k weights (v j) (hpos _)]
    exact wv j hj
  · rw [ex,ee]; exact pow_ne_zero _ bx
  · rw [ey,ee]; exact pow_ne_zero _ by'
  · rwa [ex,ey,exw,eyw]
  · rwa [ex,ey,exw,eyw]
  · exact step_two_rows p k pairs t x y _ b
  · rw [ex,ey]
    exact step_three_rows p k pairs t x y _ b

#print axioms paper_nonzero
end
end Buchi.S11
