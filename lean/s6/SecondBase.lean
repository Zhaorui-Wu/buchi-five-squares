import FirstBase
import SecondMaps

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

variable (p : ℕ) [Fact p.Prime] (d : ℕ)

theorem secondS_base (i j : Fin 5) (s : k) (hs : (pairSlope k p i j).coeff 0 = C₀ s) :
    (secondS k p i j (planeWitt k p 1 ^ d)).coeff 0 =
      C₀ s * (V₀^d - U₀^2 - ((j.val:Poly)^2 - (i.val:Poly)^2)) := by
  let ψ := WittVector.constantCoeff (p := p) (R := Poly)
  have hu : ψ (planeWitt k p 0) = U₀ := aevalIdentityIdentity (p := p) (dep := depInProof 2 22)
    (l := 0) (i := 0) (by decide)
  have hv : ψ (planeWitt k p 1) = V₀ := aevalIdentityIdentity (p := p) (dep := depInProof 2 22)
    (l := 1) (i := 0) (by decide)
  change ψ (pairSlope k p i j) = _ at hs
  change ψ (secondS k p i j (planeWitt k p 1 ^ d)) = _
  rw [secondS, map_mul, hs, map_sub, map_sub, map_pow, map_pow, hu, hv, map_sub, map_pow, map_pow,
    map_natCast, map_natCast]

theorem second_base_support (i j : Fin 5) (q : k[X]) (a : XY →₀ ℕ)
    (ha : a ∈ (Polynomial.aeval ((secondS k p i j (planeWitt k p 1 ^ d)).coeff 0) q).support) :
    ∃ m n, a = Finsupp.single u0 m + Finsupp.single v0 n := by
  refine base_support k _ ?_ q a ha
  obtain ⟨s,hs⟩ := pairSlope_base k p i j
  rw [secondS_base k p d i j s hs, ← MvPolynomial.algebraMap_eq]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (sub_mem
    (sub_mem (pow_mem (MvPolynomial.X_mem_supported.mpr (by simp)) _)
      (pow_mem (MvPolynomial.X_mem_supported.mpr (by simp)) _))
    (sub_mem (pow_mem (natCast_mem _ _) _) (pow_mem (natCast_mem _ _) _)))

variable [CharP k p]

theorem second_base_taylor (hd : 0 < d) (hp : 4 < p) (i j : Fin 5) (hij : i ≠ j) (q : k[X]) (r : ℕ)
    (he : (Polynomial.aeval ((secondS k p i j (planeWitt k p 1 ^ d)).coeff 0) q).coeff (Finsupp.single v0 (d*r)) = 0) :
    (Polynomial.taylor (centre k i j) q).coeff r = 0 := by
  obtain ⟨s,hs⟩ := pairSlope_base k p i j
  have h := pairSlope_unit k p hp i j hij s hs
  have hn : s ≠ 0 := right_ne_zero_of_mul_eq_one h
  have hc : centre k i j = -s * ((j.val:k)^2 - (i.val:k)^2) := by
    unfold centre
    linear_combination ((j.val:k) + i.val) * h
  refine base_taylor k s _ hn d hd (-C₀ s * U₀) q r ?_
  rw [hc, map_mul, map_neg, map_sub, map_pow, map_pow, map_natCast,
    map_natCast]
  rw [secondS_base k p d i j s hs] at he
  rw [show C₀ s * V₀^d + -C₀ s * U₀ * U₀ + -C₀ s * ((j.val:Poly)^2 - (i.val:Poly)^2) =
      C₀ s * (V₀^d - U₀^2 - ((j.val:Poly)^2 - (i.val:Poly)^2)) by ring]
  exact he

#print axioms second_base_taylor
end
end Buchi.S6
