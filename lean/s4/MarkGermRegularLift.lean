import MarkGermRegularRoots

open Polynomial
namespace Buchi.S4.Window
noncomputable section
variable {R S L k J : Type} [Field R] [Field S] [Field L] [Field k] [Algebra R S]

/-- One embedding for the entire family. The quadratic generators
    may be dependent; the target roots need not have compatible signs. -/
theorem extend_squares (ι : R →+* L) (v : J → S)
    (hg : IntermediateField.adjoin R (Set.range v) = ⊤)
    (hs : ∀ j, ∃ (a : R) (b : L), v j ^ 2 = algebraMap R S a ∧ b^2 = ι a) :
    ∃ φ : S →+* L, ∀ a : R, φ (algebraMap R S a) = ι a := by
  let _ := ι.toAlgebra
  suffices Nonempty (S →ₐ[R] L) by
    obtain ⟨φ⟩ := this
    exact ⟨φ.toRingHom,φ.commutes⟩
  apply IntermediateField.nonempty_algHom_of_adjoin_splits _ hg
  rintro _ ⟨j,rfl⟩
  obtain ⟨a,b,hv,hb⟩ := hs j
  let f : Polynomial R := X^2 - Polynomial.C a
  have hm : f.Monic := monic_X_pow_sub_C _ (by decide)
  have he : aeval (v j) f = 0 := by simp [f,hv]
  have hd := minpoly.dvd R (v j) he
  refine ⟨⟨f,hm,he⟩,?_⟩
  have hmap : f.map ι = X^2 - Polynomial.C (ι a) := by simp [f]
  have hdg : (f.map ι).natDegree = 2 := by rw [hmap,natDegree_X_pow_sub_C]
  have hsplit : (f.map ι).Splits :=
    Splits.of_natDegree_eq_two (x := b) hdg (by simp [hmap,hb])
  exact hsplit.of_dvd (hm.map ι).ne_zero (Polynomial.map_dvd ι hd)

theorem extend_germs (ι : R →+* LaurentSeries k) (v : J → S)
    (hg : IntermediateField.adjoin R (Set.range v) = ⊤)
    (hs : ∀ j, ∃ (a : R) (b : PowerSeries k), v j ^ 2 = algebraMap R S a ∧
      HahnSeries.ofPowerSeries ℤ k (b^2) = ι a) :
    ∃ (φ : S →+* LaurentSeries k) (w : J → PowerSeries k),
      (∀ a : R, φ (algebraMap R S a) = ι a) ∧
      ∀ j, φ (v j) = HahnSeries.ofPowerSeries ℤ k (w j) := by
  obtain ⟨φ,hφ⟩ := extend_squares ι v hg (by
    intro j
    obtain ⟨a,b,hv,hb⟩ := hs j
    exact ⟨a,HahnSeries.ofPowerSeries ℤ k b,hv,by rw [← map_pow,hb]⟩)
  have he (j : J) : ∃ w : PowerSeries k, φ (v j) = HahnSeries.ofPowerSeries ℤ k w := by
    obtain ⟨a,b,hv,hb⟩ := hs j
    have hh : φ (v j)^2 = HahnSeries.ofPowerSeries ℤ k b ^ 2 := by
      rw [← map_pow,hv,hφ,← map_pow,hb]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
    · exact ⟨b,h⟩
    · exact ⟨-b,by rw [map_neg,h]⟩
  choose w hw using he
  exact ⟨φ,w,hφ,hw⟩

#print axioms extend_germs
end
end Buchi.S4.Window
