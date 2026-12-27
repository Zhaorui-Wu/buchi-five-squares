import DoubleWitt

open Polynomial
namespace Buchi.S9
noncomputable section

variable {K : Type} [CommRing K] {m : ℕ} (p : ℕ) [Fact p.Prime]
  (f : MvPolynomial (Increments m) K)

/-- The generators of J_z with charge cutoff k = z P before clearing. -/
def charged (k : ℕ) : Set (PairSlots K m) :=
  {g | ∃ e : Increments m →₀ ℕ, wt p e ≤ k ∧ (pairShift K m p f).coeff e = g}

variable {ι : Type} (s : Finset ι) (α : ι → Increments m →₀ ℕ)
  (A : ι → (PairSlots K m)[X])

/-- Polynomial in the auxiliary parameter, with the contracted
    multipliers of low derivatives as coefficients. -/
def rowPoly : (PairSlots K m)[X] :=
  ∑ i ∈ s, A i * C ((pairShift K m p f).coeff (α i))

theorem row_bounded (d k e n : ℕ)
    (hf : ∀ b ∈ f.support, Finsupp.weight (rawWt p) b ≤ d)
    (hα : ∀ i ∈ s, wt p (α i) ≤ k)
    (ha : ∀ i ∈ s, (pairScale K m p ((A i).coeff n)).natDegree +
      (d - Finsupp.weight (rawWt p) (α i)) ≤ e) :
    (rowPoly p f s α A).coeff n ∈ bounded (pairScale K m p) (charged p f k) e := by
  rw [rowPoly, finsetSum_coeff]
  apply sum_mem
  intro i hi
  rw [coeff_mul_C]
  apply AddSubmonoid.subset_closure
  exact ⟨_, ⟨α i,hα i hi,rfl⟩, _, rfl,
    (Nat.add_le_add_left (pair_degree K m p f d hf (α i)) _).trans (ha i hi)⟩

variable {R : Type} [CommRing R]

def reduceRow (F : R[X]) (D : (Slots R m)[X]) :=
  D.map (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {F})))

/-- Use the actual leading order *after* reduction. Vanishing of
    higher coefficients mod F does not force them to vanish upstairs. -/
theorem selectRow (F : R[X]) (D : (Slots R m)[X])
    (hn : reduceRow F D ≠ 0)
    (hc : ∀ i, i ≠ 0 → (reduceRow F D).leadingCoeff.coeff i = 0) :
    let L := D.coeff (reduceRow F D).natDegree
    ¬ MvPolynomial.C F ∣ L ∧ ∀ i, i ≠ 0 → F ∣ L.coeff i := by
  let q := Ideal.Quotient.mk (Ideal.span {F})
  have hq (z : R[X]) : q z = 0 ↔ F ∣ z := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have he : (reduceRow F D).leadingCoeff =
      MvPolynomial.map q (D.coeff (reduceRow F D).natDegree) := by
    rw [leadingCoeff, reduceRow, coeff_map]
  constructor
  · intro h
    apply leadingCoeff_ne_zero.mpr hn
    rw [he]
    exact (MvPolynomial.C_dvd_iff_map_hom_eq_zero q F hq _).mp h
  · intro i hi
    have h := hc i hi
    rw [he, MvPolynomial.coeff_map, hq] at h
    exact h

variable [IsDomain K] [CharP K p]

/-- The first elimination input and the thickened equation. Before
    applying this theorem one must still construct the contracted
    combination with a nonzero W-constant leading term mod F. -/
theorem first_vertical (a d k e b : ℕ)
    (F Cstar : (Slots K m)[X]) (hf : Prime F) (hy : F.derivative ≠ 0)
    (hc : expand (Slots K m) (p^a) Cstar = F ^ (p^a))
    (df : (pairScale K m p (MvPolynomial.C F)).natDegree ≤ b)
    (hdeg : ∀ β ∈ f.support, Finsupp.weight (rawWt p) β ≤ d)
    (hα : ∀ i ∈ s, wt p (α i) ≤ k)
    (hn : reduceRow F (rowPoly p f s α A) ≠ 0)
    (hw : ∀ i, i ≠ 0 → (reduceRow F (rowPoly p f s α A)).leadingCoeff.coeff i = 0)
    (ha : ∀ i ∈ s, (pairScale K m p
      ((A i).coeff (reduceRow F (rowPoly p f s α A)).natDegree)).natDegree +
      (d - Finsupp.weight (rawWt p) (α i)) ≤ e) :
    Prime Cstar ∧ ∃ (G : (Slots K m)[X]) (B W : PairSlots K m), ¬ Cstar ∣ G ∧
      MvPolynomial.C (expand (Slots K m) (p^a) G) =
        B + MvPolynomial.C (expand (Slots K m) (p^a) Cstar) * W ∧
      (pairScale K m p (MvPolynomial.C (expand (Slots K m) (p^a) G))).natDegree ≤
        (p^a-1)*b + e - (p^a-1) ∧
      B ∈ bounded (pairScale K m p)
        (derived (wittShift (Slots K m) m p) (charged p f k) (p^a-1))
        ((p^a-1)*b + e) ∧
      (pairScale K m p W).natDegree ≤ e - (p^a-1) := by
  obtain ⟨hn',hw'⟩ := selectRow _ _ hn hw
  have dl := row_bounded p f s α A d k e _ hdeg hα ha
  obtain ⟨V,hv,dq,dv,hq⟩ :=
    first_projection (rawScale C m p) m p (raw_at_one C m p (by simp))
      F hf.ne_zero e _ hn' hw' (bounded_degree _ _ _ dl)
  exact liftVertical m p a F _ Cstar hf hy hq hc _ _ V hv _ b e df dq dv dl

#print axioms first_vertical
end
end Buchi.S9
