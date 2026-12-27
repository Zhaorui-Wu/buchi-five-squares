import SpecializeRoot

open Module IntermediateField Polynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers

private theorem frame_root (E : IntermediateField ℚ AA) [NumberField E]
    {n : ℕ} (hn : 0 < n) (a : Fin n → E) :
    ∃ (L : IntermediateField ℚ AA) (_ : NumberField L) (r : AA),
      E ≤ L ∧ finrank ℚ L ≤ n * finrank ℚ E ∧ r ∈ L ∧ L = E ⊔ ℚ⟮r⟯ ∧
      r^n + ∑ i : Fin n, (a i : AA) * r^i.val = 0 := by
  let p := X^n + ∑ i : Fin n, C (a i) * X^i.val
  have hp : p.Monic := monic_X_pow_add (degree_sum_fin_lt a)
  have hd : p.degree = n := by
    have h : (∑ i : Fin n, C (a i) * X^i.val).degree < (X^n : Polynomial E).degree := by
      rw [degree_X_pow]
      exact degree_sum_fin_lt a
    exact (degree_add_eq_left_of_degree_lt h).trans (degree_X_pow n)
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_aeval_eq_zero AA p
    (by rw [hd]; exact_mod_cast hn.ne')
  have hi : IsIntegral E r := ⟨p,hp,hr⟩
  have hdl : finrank E E⟮r⟯ ≤ n := by
    rw [adjoin.finrank hi]
    exact (natDegree_le_of_dvd (minpoly.dvd E r hr) hp.ne_zero).trans
      (natDegree_eq_of_degree_eq_some hd).le
  let L := E⟮r⟯.restrictScalars ℚ
  have : FiniteDimensional E E⟮r⟯ := adjoin.finiteDimensional hi
  have : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ E E⟮r⟯
  have hL : L = E ⊔ ℚ⟮r⟯ := restrictScalars_adjoin_eq_sup _ _ _
  refine ⟨L,{},r,hL.symm ▸ le_sup_left,?_,mem_adjoin_simple_self E r,hL,?_⟩
  · change finrank ℚ E⟮r⟯ ≤ n * finrank ℚ E
    rw [← finrank_mul_finrank ℚ E E⟮r⟯,mul_comm]
    exact Nat.mul_le_mul_right _ hdl
  · simpa only [p,map_add,map_pow,aeval_X,map_sum,map_mul,aeval_C] using! hr

private theorem frame_spans {E K : IntermediateField ℚ AA}
    (h : E ≤ K) (R S T : K) (he : K = (E ⊔ ℚ⟮(R:AA)⟯) ⊔ ℚ⟮(S:AA)⟯)
    (g : Set E) (hg : IntermediateField.adjoin ℚ g = ⊤) :
    IntermediateField.adjoin ℚ (IntermediateField.inclusion h '' g ∪ {R,S,T}) = ⊤ := by
  apply IntermediateField.lift_injective K
  rw [lift_adjoin,lift_top,Set.image_union,Set.image_image,adjoin_union]
  change IntermediateField.adjoin ℚ (Subtype.val '' g) ⊔ _ = K
  rw [← lift_adjoin,hg,lift_top,Set.image_insert_eq,Set.image_insert_eq,
    Set.image_singleton]
  apply le_antisymm
  · refine sup_le h (adjoin_le_iff.mpr ?_)
    rintro a (rfl|rfl|rfl)
    · exact R.prop
    · exact S.prop
    · exact T.prop
  · apply he.le.trans
    exact sup_le (sup_le le_sup_left (le_sup_of_le_right (adjoin_simple_le_iff.mpr
      (subset_adjoin _ _ (by simp))))) (le_sup_of_le_right (adjoin_simple_le_iff.mpr
        (subset_adjoin _ _ (by simp))))

/-- First adjoin a root of the cubic, then one of the remaining quadratic.
    The last root is already in this tower. The generating family is
    expressed internally in the resulting field, as required by SplitFrame. -/
theorem frame_splitting (E : IntermediateField ℚ AA) [NumberField E] (b c d : E) :
    ∃ (K : IntermediateField ℚ AA) (_ : NumberField K) (h : E ≤ K) (R S T : K),
      finrank ℚ K ≤ 6*finrank ℚ E ∧ R+S+T = -(IntermediateField.inclusion h b) ∧
      R*S+R*T+S*T = IntermediateField.inclusion h c ∧
      R*S*T = -(IntermediateField.inclusion h d) ∧
      ∀ g : Set E, IntermediateField.adjoin ℚ g = ⊤ →
        IntermediateField.adjoin ℚ (IntermediateField.inclusion h '' g ∪ {R,S,T}) = ⊤ := by
  obtain ⟨L,_,r,hE,hL,hrL,hL',hr⟩ := frame_root E (n := 3) (by decide) ![d,c,b]
  let B := IntermediateField.inclusion hE b + (⟨r,hrL⟩ : L)
  let A := IntermediateField.inclusion hE c + (⟨r,hrL⟩ : L) * B
  obtain ⟨K,_,s,hLK,hK,hsK,hK',hs⟩ := frame_root L (n := 2) (by decide) ![A,B]
  have h := hE.trans hLK
  let R : K := ⟨r,hLK hrL⟩
  let S : K := ⟨s,hsK⟩
  let T : K := -(IntermediateField.inclusion h b) - R - S
  have fr : r^3 + ((d:AA) + ((c:AA)*r + (b:AA)*r^2)) = 0 := by
    simpa [Fin.sum_univ_succ] using hr
  have fs : s^2 + (((c:AA) + r*((b:AA)+r)) + ((b:AA)+r)*s) = 0 := by
    change s^2 + ((A:AA) + (B:AA)*s) = 0
    simpa [Fin.sum_univ_succ] using hs
  refine ⟨K,inferInstance,h,R,S,T,by omega,by unfold T; ring,?_,?_,?_⟩
  · apply Subtype.ext
    change r*s + r*(-(b:AA)-r-s) + s*(-(b:AA)-r-s) = (c:AA)
    linear_combination -fs
  · apply Subtype.ext
    change r*s*(-(b:AA)-r-s) = -(d:AA)
    linear_combination fr - r*fs
  · apply frame_spans h R S T
    rw [hL'] at hK'
    exact hK'

#print axioms frame_splitting
end
end Buchi.S4
