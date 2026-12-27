import SquareCorrection
import PaperInput

open Polynomial Buchi.S9 Buchi.S11
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S7
noncomputable section

def mark {R : Type} [CommRing R] (x y : R) (i : Fin 5) : R :=
  x + (i.val : R)*y + (i.val : R)^2

def markProd {R : Type} [CommRing R] (x y : R) : R := ∏ i : Fin 5, mark x y i

theorem mark_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x y : R) (i : Fin 5) : f (mark x y i) = mark (f x) (f y) i := by
  simp only [mark, map_add, map_mul, map_pow, map_natCast]

theorem markProd_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x y : R) : f (markProd x y) = markProd (f x) (f y) := by
  simp only [markProd, map_prod, mark_map]

theorem mark_degree {R : Type} [CommRing R] (σ : R →+* R[X]) (x y : R) (d : ℕ)
    (hx : (σ x).natDegree ≤ d) (hy : (σ y).natDegree ≤ d) (i : Fin 5) :
    (σ (mark x y i)).natDegree ≤ d := by
  rw [mark_map,mark]
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le hx ?_)) ?_)
  · exact natDegree_mul_le.trans (by simp [hy])
  · exact natDegree_pow_le.trans (by simp)

variable (k : Type) [Field k]

def clearingPlane (n : ℕ) : k[X][X] := (markProd (C X : k[X][X]) X)^n

private theorem mark_pow_degree (n : ℕ) (i : ℕ)
    (hi : i ∈ ((markProd (C X : k[X][X]) X)^n).support) :
    (((markProd (C X : k[X][X]) X)^n).coeff i).natDegree + i ≤ n*(5*1) := by
  let τ := mapRingHom (C : k →+* k[X])
  have hx : (joint τ (C X)).natDegree ≤ 1 := by simp [joint,τ]
  have hy : (joint τ X).natDegree ≤ 1 := by simp [joint]
  have h := degree_product (joint τ) Finset.univ (mark (C X) X) 1
    (mark_degree (joint τ) _ _ _ hx hy)
  have hd : (joint τ ((markProd (C X : k[X][X]) X)^n)).natDegree ≤ n*(5*1) := by
    rw [markProd, map_pow]
    exact natDegree_pow_le_of_le _ (by simpa using h)
  generalize (markProd (C X : k[X][X]) X)^n = F at hi hd ⊢
  apply le_trans _ hd
  apply le_natDegree_of_ne_zero
  intro hz
  have he := congrArg (fun g : k[X][X] => g.coeff i) hz
  rw [joint_coeff, coeff_zero] at he
  simp only [τ, coe_mapRingHom, coeff_map, C_eq_zero] at he
  have hle (f : k[X]) (h : f ≠ 0) : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr h
  exact hle (F.coeff i) (mem_support_iff.mp hi) he

theorem clearing_degree (n : ℕ) (hn : n*(5*1) < 2^50 * BuchiS8.A)
    (i : ℕ) (hi : i ∈ (clearingPlane k n).support) :
    ((clearingPlane k n).coeff i).natDegree + i < 2^50 * BuchiS8.A :=
  (mark_pow_degree k n i hi).trans_lt hn

#print axioms clearing_degree
end
end Buchi.S7
