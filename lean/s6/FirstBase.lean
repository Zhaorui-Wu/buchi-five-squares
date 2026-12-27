import FirstCols
import PaperCentres
import ContactCharts

open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
open Buchi.S6.Lattice
open Polynomial

namespace Buchi.S6
noncomputable section

variable (k : Type) [Field k]
local notation "Poly" => MvPolynomial XY k
local notation "U₀" => (MvPolynomial.X u0 : Poly)
local notation "V₀" => (MvPolynomial.X v0 : Poly)
local notation "C₀" => (MvPolynomial.C : k →+* Poly)

/-- Ignore the terms divisible by U₀, then read the free univariate
coefficient through the map V₀ ↦ s V₀^d. -/
private theorem base_lift (s : k) (d : ℕ) (hd : 0 < d) (U : Poly) (q : k[X]) (r : ℕ) :
    (Polynomial.aeval (C₀ s * V₀^d + U * U₀) q).coeff (Finsupp.single v0 (d*r)) =
      q.coeff r * s^r := by
  induction q using Polynomial.induction_on generalizing r with
  | C a =>
    rw [Polynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C, Polynomial.coeff_C]
    cases r with
    | zero => simp
    | succ r =>
      have hn : (0 : XY →₀ ℕ) ≠ Finsupp.single v0 (d*(r+1)) :=
        Ne.symm (Finsupp.single_ne_zero.mpr (Nat.mul_pos hd (Nat.succ_pos r)).ne')
      rw [ite_eq_right hn, ite_eq_right (by omega), zero_mul]
  | add p q h₁ h₂ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, h₁, h₂, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← mul_assoc _ U,
      MvPolynomial.coeff_mul_X']
    rw [ite_eq_right (by simp [Finsupp.mem_support_iff, Ne.symm uv]), add_zero,
      MvPolynomial.C_mul_X_pow_eq_monomial]
    cases r with
    | zero =>
      rw [Nat.mul_zero, Finsupp.single_zero, Polynomial.coeff_mul_X_zero, zero_mul,
        MvPolynomial.coeff_mul_monomial', ite_eq_right]
      rw [Finsupp.single_le_iff, Finsupp.zero_apply]
      exact not_le.mpr hd
    | succ r =>
      rw [MvPolynomial.C_mul_X_pow_eq_monomial] at ih
      rw [Nat.mul_succ, Finsupp.single_add, MvPolynomial.coeff_mul_monomial,
        ih r, Polynomial.coeff_mul_X, pow_succ, mul_assoc]

theorem base_taylor (s c : k) (hs : s ≠ 0) (d : ℕ) (hd : 0 < d) (U : Poly)
    (q : k[X]) (r : ℕ)
    (he : (Polynomial.aeval (C₀ s * V₀^d + U * U₀ + C₀ c) q).coeff
      (Finsupp.single v0 (d*r)) = 0) :
    (Polynomial.taylor c q).coeff r = 0 := by
  have h := base_lift k s d hd U (Polynomial.taylor c q) r
  rw [Polynomial.taylor_apply, Polynomial.aeval_comp, map_add, Polynomial.aeval_X,
    Polynomial.aeval_C, MvPolynomial.algebraMap_eq, he] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero _ hs)

theorem base_support (P : Poly) (hP : P ∈ MvPolynomial.supported k ({u0,v0} : Set XY))
    (q : k[X]) (a : XY →₀ ℕ) (ha : a ∈ (Polynomial.aeval P q).support) :
    ∃ m n, a = Finsupp.single u0 m + Finsupp.single v0 n := by
  have h : Polynomial.aeval P q ∈ MvPolynomial.supported k ({u0,v0} : Set XY) := by
    clear ha
    induction q using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem hP _)
  refine ⟨a u0, a v0, ?_⟩
  ext x
  by_cases hu : x = u0
  · subst x; simp [Ne.symm uv]
  by_cases hv : x = v0
  · subst x; simp [uv]
  have hx : a x = 0 := by
    by_contra hn
    have hm : x ∈ ({u0,v0} : Set XY) := (MvPolynomial.mem_supported.mp h)
      ((MvPolynomial.mem_vars_iff_mem_support _).mpr
        ⟨a, ha, Finsupp.mem_support_iff.mpr hn⟩)
    simp [hu, hv] at hm
  simp [hu, hv, hx]

variable (p : ℕ) [Fact p.Prime]
local notation "W" => WittVector p Poly

theorem pairSlope_base (i j : Fin 5) :
    ∃ s : k, (pairSlope k p i j).coeff 0 = C₀ s := by
  unfold pairSlope
  rw [WittVector.map_coeff]
  exact ⟨_,rfl⟩

theorem pairS_base (i j : Fin 5) (s : k) (hs : (pairSlope k p i j).coeff 0 = C₀ s) :
    (pairS k p i j).coeff 0 =
      C₀ s * (V₀ - U₀ - ((j.val:Poly)^2 - (i.val:Poly)^2)) := by
  let ψ := WittVector.constantCoeff (p := p) (R := Poly)
  have hu : ψ (planeWitt k p 0) = U₀ := aevalIdentityIdentity (p := p) (dep := depInProof 2 22)
    (l := 0) (i := 0) (by decide)
  have hv : ψ (planeWitt k p 1) = V₀ := aevalIdentityIdentity (p := p) (dep := depInProof 2 22)
    (l := 1) (i := 0) (by decide)
  change ψ (pairSlope k p i j) = _ at hs
  change ψ (pairS k p i j) = _
  rw [pairS, map_mul, hs, map_sub, map_sub, hu, hv, map_sub, map_pow, map_pow,
    map_natCast, map_natCast]

theorem first_base_support (i j : Fin 5) (q : k[X]) (a : XY →₀ ℕ)
    (ha : a ∈ (Polynomial.aeval ((pairS k p i j).coeff 0) q).support) :
    ∃ m n, a = Finsupp.single u0 m + Finsupp.single v0 n := by
  refine base_support k _ ?_ q a ha
  obtain ⟨s,hs⟩ := pairSlope_base k p i j
  rw [pairS_base k p i j s hs, ← MvPolynomial.algebraMap_eq]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (sub_mem
    (sub_mem (MvPolynomial.X_mem_supported.mpr (by simp))
      (MvPolynomial.X_mem_supported.mpr (by simp)))
    (sub_mem (pow_mem (natCast_mem _ _) _) (pow_mem (natCast_mem _ _) _)))

variable [CharP k p]

theorem pairSlope_unit (hp : 4 < p) (i j : Fin 5) (hij : i ≠ j) (s : k)
    (hs : (pairSlope k p i j).coeff 0 = C₀ s) : ((j.val:k) - i.val) * s = 1 := by
  let ψ := WittVector.constantCoeff (p := p) (R := Poly)
  change ψ (pairSlope k p i j) = _ at hs
  have h := congrArg ψ (pairSlope_mul k p hp i j hij)
  rw [map_mul, map_sub, map_natCast, map_natCast, hs, map_one] at h
  apply MvPolynomial.C_injective (σ := XY)
  rw [map_mul, map_sub, map_natCast, map_natCast, map_one]
  exact h

theorem first_base_taylor (hp : 4 < p) (i j : Fin 5) (hij : i ≠ j) (q : k[X]) (r : ℕ)
    (he : (Polynomial.aeval ((pairS k p i j).coeff 0) q).coeff (Finsupp.single v0 r) = 0) :
    (Polynomial.taylor (centre k i j) q).coeff r = 0 := by
  obtain ⟨s,hs⟩ := pairSlope_base k p i j
  have h := pairSlope_unit k p hp i j hij s hs
  have hn : s ≠ 0 := right_ne_zero_of_mul_eq_one h
  have hc : centre k i j = -s * ((j.val:k)^2 - (i.val:k)^2) := by
    unfold centre
    linear_combination ((j.val:k) + i.val) * h
  refine base_taylor k s _ hn 1 Nat.zero_lt_one (-C₀ s) q r ?_
  rw [one_mul, pow_one, hc, map_mul, map_neg, map_sub, map_pow, map_pow, map_natCast,
    map_natCast]
  rw [pairS_base k p i j s hs] at he
  rw [show C₀ s * V₀ + -C₀ s * U₀ + -C₀ s * ((j.val:Poly)^2 - (i.val:Poly)^2) =
      C₀ s * (V₀ - U₀ - ((j.val:Poly)^2 - (i.val:Poly)^2)) by ring]
  exact he

end
end Buchi.S6
