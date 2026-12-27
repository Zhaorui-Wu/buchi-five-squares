import BaseFacts

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Buchi.S11 Buchi.S11.PrimeRecursion
open MvPolynomial
namespace Buchi.S7
noncomputable section

abbrev ErrorIndex (κ : Type) := ProjectiveVarietiesCondition (fun _ : κ => 22)
def errorWeight {κ : Type} (p : ℕ) (a : ErrorIndex κ) : ℕ :=
  Finsupp.weight (fun v => p^v.1.2) a

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι κ J : Type}
    (ρ : κ → MvPolynomial ι ℤ)
local notation "S" => idealMvPowerSeries K (fun _ : ι => 22)
local notation "P" => p ^ 21
local notation "σ" => actualScale K ι p 21
local notation "Δ" => submoduleInProof_15 p K 22 primeK (labelledEquations p K ρ)
local notation "J₀" => (16 * (M₁ : ℝ))

/-- Keep the pure discrepancy monomial separate from its multiplier. -/
def eqError (a : ErrorIndex κ) : S :=
  ∏ v ∈ a.support, (labelledEquations p K ρ v.1.1).coeff v.1.2 ^ a v

theorem eqError_mem (a : ErrorIndex κ)
    (lo : P ≤ errorWeight p a) (hi : errorWeight p a ≤ primeK*P) :
    eqError p K ρ a ∈ Δ := by
  have pos : 0 < (p:ℝ)^21 := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hlo : 1 ≤ asIdealEqP p 1 a := by
    rw [← mul_le_mul_iff_left₀ pos, actual_weight_eq p 21, one_mul]
    exact_mod_cast lo
  have hhi : asIdealEqP p 1 a ≤ (primeK:ℝ) := by
    rw [← mul_le_mul_iff_left₀ pos, actual_weight_eq p 21]
    exact_mod_cast hi
  refine ⟨monomial a 1, ⟨?_, ?_⟩, ?_⟩
  · change monomial a 1 ∈ submoduleDep_3 p (fun _ : κ => 22) K 1 1
    rw [submoduleDep_3, monomial_mem_restrictSupport]
    exact Or.inl hlo
  · change monomial a 1 ∈ submoduleDep p (fun _ : κ => 22) K 1 primeK
    rw [submoduleDep, monomial_mem_restrictSupport]
    exact Or.inl hhi
  · change ev K (fun _ : κ => 22) (labelledEquations p K ρ) (monomial a 1) = _
    rw [ev, aeval_monomial, map_one, one_mul]
    rfl

/-- One divisor position has its own bounded quotient and its own finite
family of error terms; no ideal closure is assumed. -/
def FirstExpansion (f U : S) : Prop :=
  ∃ (L : S) (t : Finset (ErrorIndex κ)) (m : ErrorIndex κ → S),
    f = U*L + ∑ a ∈ t, eqError p K ρ a * m a ∧
    (σ L).natDegree ≤ primeK*P ∧
    ∀ a ∈ t, P ≤ errorWeight p a ∧ errorWeight p a ≤ primeK*P ∧
      (σ (m a)).natDegree ≤ primeK*P

theorem first_null (u : ℕ → J → MvPolynomial ι ℤ) (g : ℕ → J → ℕ)
    (w : ι → ℝ) (γ : ℕ → ℝ) (cap : ℝ) (f : S)
    (hd : (σ f).natDegree ≤ primeK*P) (hc : actualCost p K 22 w f ≤ cap)
    (hγ : cap / J₀ ≤ γ 0)
    (h : ∀ j, FirstExpansion p K ρ f (labelledRows p K u g 0 j)) :
    f ∈ PrimeRecursion.null p K 22 primeK (labelledEquations p K ρ)
      (fun i => w i / J₀) γ (labelledRows p K u g) 1 := by
  have hj : 0 < J₀ := by unfold M₁; positivity
  have hw := actualCost_mem_div J₀ hj hc
  rw [null_step _ _ _ _ _ _ _ _ 0]
  refine Submodule.mem_sup_right ⟨⟨actual_degree p 21 f primeK hd, ?_⟩,
    (Submodule.mem_iInf _).mpr ?_⟩
  · exact fun _ ha => (show _ ≤ cap / J₀ from hw ha).trans hγ
  · intro j
    obtain ⟨L,t,m,he,dL,ht⟩ := h j
    rw [he]
    apply Submodule.add_mem
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))))
        (actual_degree p 21 L primeK dL)
    · apply Submodule.sum_mem
      intro a ha
      obtain ⟨lo,hi,dm⟩ := ht a ha
      exact Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_right (eqError_mem p K ρ a lo hi)))
        (actual_degree p 21 _ primeK dm)

def baseSlot (i : ι) : S :=
  X (⟨(i,0), Nat.zero_lt_succ 21⟩ : elimInr (fun _ : ι => 22))

omit [Fact p.Prime] in
theorem first_pair_eq (pairs : Fin 10 → MvPolynomial ι ℤ) (t x y : ι) (neg : Bool)
    (b : ℕ) (j : Fin 10) (l r : ι) (hp : pairs j = X l * X r) :
    labelledRows p K (paperRows pairs t x y neg) (paperPowers b) 0 j =
      (baseSlot K l * baseSlot K r)^(b*P) := by
  rw [labelledRows_eq]
  change baseMap p K (pairs j) ^ b = _
  rw [hp, map_mul]
  change (baseLabel p K l * baseLabel p K r)^b = _
  rw [base_label, base_label, ← mul_pow, ← pow_mul, Nat.mul_comm]
  rfl

theorem paper_first_null (labels : ι → ℤ) (pairs : Fin 10 → MvPolynomial ι ℤ)
    (t x y : ι) (b : ℕ) (l r : Fin 10 → ι) (hp : ∀ j, pairs j = X (l j) * X (r j))
    (w : ι → ℝ) (γ : ℕ → ℝ) (cap : ℝ) (f : S)
    (hd : (σ f).natDegree ≤ primeK*P) (hc : actualCost p K 22 w f ≤ cap)
    (hγ : cap / J₀ ≤ γ 0)
    (h : ∀ j, FirstExpansion p K ρ f ((baseSlot K (l j)*baseSlot K (r j))^(b*P))) :
    f ∈ PrimeRecursion.null p K 22 primeK (labelledEquations p K ρ)
      (fun i => w i / J₀) γ (labelledRows p K
        (paperRows pairs t x y (decide (labels x * labels y < 0))) (paperPowers b)) 1 := by
  apply first_null p K ρ _ _ w γ cap f hd hc hγ
  intro j
  rw [first_pair_eq p K pairs t x y _ b j _ _ (hp j)]
  exact h j

#print axioms eqError_mem
#print axioms first_null
#print axioms paper_first_null
end
end Buchi.S7
