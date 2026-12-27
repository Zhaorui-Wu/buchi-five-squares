import TriProd
import FirstBase

open Arithmetic.WittCoordinateVanishing.Buchi06
open Buchi.S6.Lattice
open Polynomial

namespace Buchi.S6
noncomputable section
variable (k : Type) [Field k] (p : ℕ)
local notation "Poly" => MvPolynomial XY k
local notation "Tag" => (Σ _ : XY →₀ ℕ, ℕ)

variable (E : MvPolynomial XY k →ₐ[k] MvPolynomial XY k) (h : XY → ℕ) (hE : TriGood p E h) (h0 : h u0 = 0)

include hE h0

/-- The highest second-vector weight is the positive monomial with
its diagonal base shift, times the transformed free polynomial. -/
private theorem tri_profile (a : XY →₀ ℕ) (ha : blank a) (u : ℕ) (q : k[X])
    (hs : ∀ z ∈ (Polynomial.aeval (E (MvPolynomial.X v0)) q).support,
      ∃ m n, z = Finsupp.single u0 m + Finsupp.single v0 n) :
    (triScale k p (E (blockPoly k a u q))).natDegree ≤ triDeg p a ∧
    ∃ c : k, c ≠ 0 ∧ (triScale k p (E (blockPoly k a u q))).coeff (triDeg p a) =
      MvPolynomial.monomial (fill a u (Finsupp.weight h a)) c *
        Polynomial.aeval (E (MvPolynomial.X v0)) q := by
  let e := a + Finsupp.single u0 u
  have hv : e v0 = 0 := by simp [e, ha.2, uv]
  have hw : Finsupp.weight h e = Finsupp.weight h a := by
    rw [show e = a + Finsupp.single u0 u by rfl, map_add, Finsupp.weight_single, h0,
      smul_zero, add_zero]
  have ht : triDeg p e = triDeg p a := by
    simpa [fill, e] using tri_fill p a u 0
  obtain ⟨hd,c,hc,he⟩ := tri_prod k p E h hE e hv
  rw [ht] at hd he
  rw [hw] at he
  rw [blockPoly, map_mul, ← Polynomial.aeval_algHom_apply, map_mul, tri_base k p _ hs]
  constructor
  · exact (natDegree_mul_C_le _ _).trans hd
  · refine ⟨c,hc,?_⟩
    rw [coeff_mul_C]
    exact congrArg (fun P : Poly => P * Polynomial.aeval (E (MvPolynomial.X v0)) q) he

/-- A row of an earlier block cannot be hit. At equal positive weight,
a nonzero coefficient forces the same array and a weakly larger first
base exponent. -/
theorem tri_zero (a b : XY →₀ ℕ) (ha : blank a) (hb : blank b) (u v r : ℕ) (q : k[X])
    (hs : ∀ z ∈ (Polynomial.aeval (E (MvPolynomial.X v0)) q).support,
      ∃ m n, z = Finsupp.single u0 m + Finsupp.single v0 n)
    (hlt : @LT.lt Tag (triOrder p).toLT ⟨b,v⟩ ⟨a,u⟩) :
    (E (blockPoly k a u q)).coeff (fill b v r) = 0 := by
  obtain ⟨hd,c,_,he⟩ := tri_profile k p E h hE h0 a ha u q hs
  rw [← tri_extract k p _ (fill b v r), tri_fill]
  rcases tri_compare p a b u v hlt with h|⟨hw,hor⟩
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt h)]
    rfl
  rw [← hw, he]
  by_contra hn
  obtain ⟨x,hx,y,hy,heq⟩ := Finset.mem_add.mp
    (MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hn))
  have hx' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hx)
  obtain ⟨m,n,hy'⟩ := hs y hy
  rw [hx', hy'] at heq
  have heq' : fill a (u+m) (Finsupp.weight h a + n) = fill b v r := by
    rw [← heq]
    simp only [fill, Finsupp.single_add]
    ac_rfl
  obtain ⟨hab,hu,_⟩ := fill_inj ha hb _ _ _ _ heq'
  exact hor.elim (fun hh => by omega) (fun hne => hne hab.symm)

/-- On the diagonal the shift is accounted for exactly, and the
remaining scalar is nonzero. -/
theorem tri_diag (a : XY →₀ ℕ) (ha : blank a) (u r : ℕ) (q : k[X])
    (hs : ∀ z ∈ (Polynomial.aeval (E (MvPolynomial.X v0)) q).support,
      ∃ m n, z = Finsupp.single u0 m + Finsupp.single v0 n)
    (he : (E (blockPoly k a u q)).coeff (fill a u (r + Finsupp.weight h a)) = 0) :
    (Polynomial.aeval (E (MvPolynomial.X v0)) q).coeff (Finsupp.single v0 r) = 0 := by
  obtain ⟨_,c,hc,ht⟩ := tri_profile k p E h hE h0 a ha u q hs
  rw [← tri_extract k p _ (fill a u _), tri_fill, ht] at he
  have heq : fill a u (r + Finsupp.weight h a) =
      fill a u (Finsupp.weight h a) + Finsupp.single v0 r := by
    rw [add_comm r, fill, Finsupp.single_add, ← add_assoc]
    rfl
  rw [heq, MvPolynomial.coeff_monomial_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hc

end
end Buchi.S6
