import Mathlib

/-! Substitution and the four-conjugate product for the projected cubic.
The signs are on the roots, *before* taking differences. We use the
coordinates (δ₁, δ₂ + t δ₃, δ₃) in which a basepoint-free pencil was chosen. -/
namespace Buchi.S2.FourKind
noncomputable section
open MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

abbrev Ternary (K : Type) [Field K] := MvPolynomial (Fin 3) K

theorem bind_degree_le (F : Ternary K) (V : Fin 3 → Ternary K)
    (hv : ∀ i, (V i).totalDegree ≤ 1) : (bind₁ V F).totalDegree ≤ F.totalDegree := by
  conv_lhs => rw [F.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun d hd => ?_
  rw [bind₁_monomial]
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd ..).trans (le_trans ?_ (le_totalDegree hd))
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun i _ => ?_
  exact (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left (d i) (hv i))

def rootSign (s : Bool) (x : R) : R := if s then -x else x

def inPencil (t : R) (a b c d : Bool) (u v w : R) : Fin 3 → R :=
  ![rootSign b v - rootSign a u, rootSign c w - rootSign a u +
    t * (rootSign d 1 - rootSign a u), rootSign d 1 - rootSign a u]

def onRoots (t : K) (a b c d : Bool) (F : Ternary K) : Ternary K :=
  bind₁ (inPencil (C t) a b c d (X 0) (X 1) (X 2)) F

theorem onRoots_degree (t : K) (a b c d : Bool) (F : Ternary K) :
    (onRoots t a b c d F).totalDegree ≤ F.totalDegree := by
  have hX (s : Bool) (i : Fin 3) :
      (rootSign s (X i : Ternary K)).totalDegree ≤ 1 := by
    cases s <;> simp [rootSign, totalDegree_neg]
  have h1 : (rootSign d (1 : Ternary K)).totalDegree ≤ 1 := by
    cases d <;> simp [rootSign, totalDegree_neg]
  have hY := (totalDegree_sub ..).trans (max_le h1 (hX a 0))
  apply bind_degree_le
  intro i
  fin_cases i
  · exact (totalDegree_sub ..).trans (max_le (hX b 1) (hX a 0))
  · refine (totalDegree_add ..).trans
      (max_le ((totalDegree_sub ..).trans (max_le (hX c 2) (hX a 0))) ?_)
    exact (totalDegree_mul ..).trans (by simpa using hY)
  · exact hY

theorem eval_onRoots (t : K) (a b c d : Bool) (F : Ternary K) (u v w : R) :
    aeval ![u,v,w] (onRoots t a b c d F) =
      aeval (inPencil (algebraMap K R t) a b c d u v w) F := by
  rw [onRoots, aeval_bind₁]
  congr 2
  funext i
  have he (s : Bool) (Z : Ternary K) :
      aeval ![u,v,w] (rootSign s Z) = rootSign s (aeval ![u,v,w] Z) := by
    cases s <;> simp [rootSign]
  fin_cases i <;> simp [inPencil, he]

def deckProduct (G : Ternary K) : Ternary K :=
  G * bind₁ ![X 0,-X 1,-X 2] G * bind₁ ![-X 0,X 1,-X 2] G * bind₁ ![-X 0,-X 1,X 2] G

theorem deckProduct_degree (G : Ternary K) :
    (deckProduct G).totalDegree ≤ 4 * G.totalDegree := by
  unfold deckProduct
  have he : 4 * G.totalDegree = G.totalDegree + G.totalDegree + G.totalDegree + G.totalDegree := by omega
  rw [he]
  refine (totalDegree_mul ..).trans (Nat.add_le_add ?_ ?_)
  · refine (totalDegree_mul ..).trans (Nat.add_le_add ?_ ?_)
    · refine (totalDegree_mul ..).trans (Nat.add_le_add le_rfl ?_)
      apply bind_degree_le; intro i; fin_cases i <;> simp [totalDegree_neg]
    · apply bind_degree_le; intro i; fin_cases i <;> simp [totalDegree_neg]
  · apply bind_degree_le; intro i; fin_cases i <;> simp [totalDegree_neg]

theorem eval_deckProduct (G : Ternary K) (u v w : R) :
    aeval ![u,v,w] (deckProduct G) = aeval ![u,v,w] G * aeval ![u,-v,-w] G *
      aeval ![-u,v,-w] G * aeval ![-u,-v,w] G := by
  simp only [deckProduct,map_mul,aeval_bind₁]
  apply congrArg₂ (· * ·)
  · apply congrArg₂ (· * ·)
    · apply congrArg (aeval ![u,v,w] G * ·)
      congr 2
      funext i
      fin_cases i <;> simp
    · congr 2
      funext i
      fin_cases i <;> simp
  · congr 2
    funext i
    fin_cases i <;> simp

theorem eval_deck_trace (G : Ternary K) (u v w : R) :
    aeval ![u,v,w] (deckProduct G) + aeval ![u,-v,-w] (deckProduct G) +
    aeval ![-u,v,-w] (deckProduct G) + aeval ![-u,-v,w] (deckProduct G) =
    4 * aeval ![u,v,w] (deckProduct G) := by
  simp only [eval_deckProduct,neg_neg]
  ring

open WeierstrassCurve.Affine
def regular (W : WeierstrassCurve.Affine K) (p q : Polynomial K) : W.CoordinateRing :=
  p • 1 + q • CoordinateRing.mk W Polynomial.X

theorem regular_bound (W : WeierstrassCurve.Affine K) {p q : Polynomial K} {n : ℕ}
    (hp : p.natDegree ≤ 2*n) (hq : q = 0 ∨ q.natDegree+2 ≤ 2*n) :
    (Algebra.norm (Polynomial K) (regular W p q)).natDegree ≤ 4*n := by
  rw [Polynomial.natDegree_le_iff_degree_le,regular,CoordinateRing.degree_norm_smul_basis]
  apply max_le
  · grw [Polynomial.degree_le_natDegree]
    rw [two_nsmul]
    exact_mod_cast (show p.natDegree+p.natDegree ≤ 4*n by omega)
  · rcases hq with rfl|hq
    · simp
    grw [Polynomial.degree_le_natDegree]
    rw [two_nsmul]
    exact_mod_cast (show q.natDegree+q.natDegree + 3 ≤ 4*n by omega)

#print axioms regular_bound
#print axioms eval_deck_trace
end
end Buchi.S2.FourKind
