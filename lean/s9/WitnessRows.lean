import FlattenPair
import FirstInput
import ContractBox

open Polynomial
namespace Buchi.S9
noncomputable section

variable {k : Type} [Field k] {m : ℕ} {J : Type}

/-- Dehomogenization keeps the witness nonzero modulo the reduced curve.
    The z-variable cannot vanish there: setting z=1 would make F a unit. -/
theorem flatten_not_dvd (p : ℕ) (C G : BoxSlots k m) (c n : ℕ)
    (F : (Slots k m)[X]) (hf : Prime F) (hC : Prime C)
    (hc : MvPolynomial.IsWeightedHomogeneous (hWeight p) C c)
    (hg : MvPolynomial.IsWeightedHomogeneous (hWeight p) G n)
    (hCF : flattenPair k m C = MvPolynomial.C F)
    (hn : ¬ C ∣ G) :
    ¬ MvPolynomial.C F ∣ flattenPair k m G := by
  have hx : ¬ C ∣ MvPolynomial.X none := by
    intro hd
    have h := map_dvd (flattenPair k m) hd
    rw [hCF, show flattenPair k m (MvPolynomial.X none) = 1 by simp [flattenPair]] at h
    have hh := map_dvd MvPolynomial.constantCoeff h
    rw [MvPolynomial.constantCoeff_C, map_one] at hh
    exact hf.not_isUnit (isUnit_iff_dvd_one.mpr hh)
  rw [← hCF]
  intro hd
  have h := map_dvd (unpackPair k m) hd
  rw [unpack_flatten, unpack_flatten] at h
  exact dehomAtOne_not_dvd none rfl hC hg hc hn hx h

/-- A contracted equation supplies a parameter-independent row: its
    reduction has degree zero and the reduced coefficient is W-free. -/
theorem constant_row {R : Type} [CommRing R] (F : R[X]) (L G B : Slots R m)
    (he : G = L + B * MvPolynomial.C F)
    (hn : ¬ MvPolynomial.C F ∣ G)
    (hs : G = MvPolynomial.C (MvPolynomial.constantCoeff G)) :
    reduceRow F (C L) ≠ 0 ∧
    (∀ i, i ≠ 0 → (reduceRow F (C L)).leadingCoeff.coeff i = 0) ∧
    (reduceRow F (C L)).natDegree = 0 := by
  let q := Ideal.Quotient.mk (Ideal.span {F})
  have hq (a : R[X]) : q a = 0 ↔ F ∣ a := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hnon : MvPolynomial.map q G ≠ 0 :=
    mt (MvPolynomial.C_dvd_iff_map_hom_eq_zero q F hq G).mpr hn
  have hm : reduceRow F (C L) = C (MvPolynomial.map q G) := by
    rw [reduceRow, map_C, he, map_add, map_mul, MvPolynomial.map_C, (hq _).mpr (dvd_refl _),
      map_zero, mul_zero, add_zero]
  rw [hm, leadingCoeff_C, natDegree_C]
  refine ⟨C_ne_zero.mpr hnon,?_,rfl⟩
  intro i hi
  rw [hs, MvPolynomial.map_C, MvPolynomial.coeff_C_of_ne_zero hi]

theorem witness_rows (p : ℕ) [Fact p.Prime] (f : MvPolynomial (Increments m) k)
    (F : (Slots k m)[X]) (hf : Prime F) (H : BoxSlots k m) (c : ℕ)
    (U : J → BoxSlots k m) (u : J → ℕ) (α : J → Increments m →₀ ℕ) (n : ℕ)
    (hC : Prime H) (hc : MvPolynomial.IsWeightedHomogeneous (hWeight p) H c)
    (hCF : flattenPair k m H = MvPolynomial.C F)
    (hU : ∀ i, flattenPair k m (U i) = (pairShift k m p f).coeff (α i))
    (hw : Witness (hWeight p) (retained m) H c U u n) :
    ∃ (s : Finset J) (A : J → (PairSlots k m)[X]),
      reduceRow F (rowPoly p f s α A) ≠ 0 ∧
      (∀ i, i ≠ 0 → (reduceRow F (rowPoly p f s α A)).leadingCoeff.coeff i = 0) ∧
      ∀ i ∈ s, (pairScale k m p
        ((A i).coeff (reduceRow F (rowPoly p f s α A)).natDegree)).natDegree ≤ n-u i := by
  obtain ⟨G,s,A,B,hn,hs,hg,he,ha,_,_⟩ := hw
  let D (i : J) := C (flattenPair k m (A i))
  have h := congrArg (flattenPair k m) he
  simp only [map_add, map_sum, map_mul, hCF, hU] at h
  obtain ⟨hn',hw',hd⟩ := constant_row F _ _ _ h
    (flatten_not_dvd p H G c n F hf hC hc hg hCF hn) (flatten_retained k m G hs)
  have hrow : rowPoly p f s α D =
      C (∑ i ∈ s, flattenPair k m (A i) * (pairShift k m p f).coeff (α i)) := by
    simp only [rowPoly, D, map_sum, map_mul]
  refine ⟨s,D,?_⟩
  rw [hrow]
  refine ⟨hn',hw',?_⟩
  intro i _
  rw [hd]
  simp only [D,coeff_C_zero]
  exact flatten_degree k m p (A i) _ (ha i).1

#print axioms witness_rows
end
end Buchi.S9
