import CoefficientLift
open Polynomial

namespace Buchi.S9
variable {K : Type*} [Field K]

/-- Any truncated multiplicative shift with the right constant term
    fixes p^b-th powers through order min(P,p^b)−1. -/
theorem shift_power (p P : ℕ) [Fact p.Prime] [CharP K p]
    (θ : K → K[X]) (h0 : ∀ u, (θ u).coeff 0 = u)
    (hm : ∀ u v, X^P ∣ θ (u*v) - θ u * θ v) (ho : X^P ∣ θ 1 - 1)
    (b : ℕ) (u : K) : X^(min P (p^b)) ∣ θ (u^(p^b)) - C (u^(p^b)) := by
  have hpow : ∀ n : ℕ, X^P ∣ θ (u^n) - θ u ^ n := by
    intro n
    induction n with
    | zero => simpa using ho
    | succ n ih =>
      have h := dvd_add (hm (u^n) u) (dvd_mul_of_dvd_left ih (θ u))
      rwa [sub_mul, sub_add_sub_cancel, ← pow_succ, ← pow_succ] at h
  have hd : X ∣ θ u - C u := by rw [X_dvd_iff, coeff_sub, h0, coeff_C_zero, sub_self]
  have he := pow_dvd_pow_of_dvd hd (p^b)
  rw [sub_pow_char_pow _ _ b (p := p), ← map_pow] at he
  have h := dvd_add ((pow_dvd_pow X (min_le_left P (p^b))).trans (hpow (p^b)))
    ((pow_dvd_pow X (min_le_right P (p^b))).trans he)
  rwa [sub_add_sub_cancel] at h

/-- Coefficient translation used in §9.3. It is a truncated shift of
    the entire coefficient field, not just its polynomial subring.
    Its first coefficient is a K^p-linear derivation carrying x to 1. -/
theorem coefficient_shift (k : Type*) [Field k] [Algebra k K]
    (p a : ℕ) [Fact p.Prime] [CharP K p]
    (x : K) [Algebra.IsSeparable (IntermediateField.adjoin k ({x} : Set K)) K]
    (ht : Transcendental k x) (ha : 0 < a) :
    ∃ (θ : K → K[X]) (d : Derivation (frobenius K p).fieldRange K K),
      (∀ u, (θ u).coeff 0 = u) ∧ (∀ u, (θ u).coeff 1 = d u) ∧ d x = 1 ∧
      (X^(p^a) ∣ θ x - (C x + X)) ∧
      (∀ u v, X^(p^a) ∣ θ (u+v) - (θ u + θ v)) ∧
      (∀ u v, X^(p^a) ∣ θ (u*v) - θ u * θ v) ∧
      (∀ u, X^(p^a) ∣ θ (u^(p^a)) - C (u^(p^a))) ∧
      (X^(p^a) ∣ θ 1 - 1) ∧ (X^(p^a) ∣ θ 0) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hle : p ≤ p^a := le_self_pow₀ hp.le ha.ne'
  have hgt := hp.trans_le hle
  obtain ⟨θ,h0,hx,hadd,hm,ho,hz⟩ := coefficient_lift k (p^a) x ht (by omega)
  let D := fun u => (θ u).coeff 1
  have hd : ∀ u v, D (u+v) = D u + D v := by
    intro u v
    have h := X_pow_dvd_iff.mp (hadd u v) 1 hgt
    rw [coeff_sub, sub_eq_zero, coeff_add] at h
    exact h
  have hl : ∀ u v, D (u*v) = u * D v + v * D u := by
    intro u v
    have h := X_pow_dvd_iff.mp (hm u v) 1 hgt
    rw [coeff_sub, sub_eq_zero, mul_coeff_one, h0, h0, mul_comm ((θ u).coeff 1) v] at h
    exact h
  have hc : ∀ c : (frobenius K p).fieldRange, D (c : K) = 0 := by
    intro c
    obtain ⟨u, hu⟩ := c.property
    change u^p = (c : K) at hu
    have h := shift_power p _ θ h0 hm ho 1 u
    rw [pow_one, min_eq_right hle, hu] at h
    have he := X_pow_dvd_iff.mp h 1 hp
    rw [coeff_sub, coeff_C, ite_eq_right (by decide), sub_zero] at he
    exact he
  have hD1 : D 1 = 0 := by
    have h := X_pow_dvd_iff.mp ho 1 hgt
    rw [coeff_sub, coeff_one, ite_eq_right (by decide), sub_zero] at h
    exact h
  let d : Derivation (frobenius K p).fieldRange K K := {
    toFun := D
    map_add' := hd
    map_smul' := by
      intro c u
      change D ((c : K) * u) = (c : K) * D u
      rw [hl, hc, mul_zero, add_zero]
    map_one_eq_zero' := hD1
    leibniz' := hl }
  refine ⟨θ,d,h0,fun _ => rfl,?_,hx,hadd,hm,?_,ho,hz⟩
  · have h := X_pow_dvd_iff.mp hx 1 hgt
    rw [coeff_sub, sub_eq_zero, coeff_add, coeff_C, ite_eq_right (by decide), zero_add,
      coeff_X_one] at h
    exact h
  · intro u
    simpa only [min_self] using shift_power p _ θ h0 hm ho a u

#print axioms coefficient_shift
end Buchi.S9
