import GermNormalBasis

open Module IntermediateField PowerSeries Buchi.S4.Window
open MordellPlaneCurves.Arithmetic.PlaneModel

namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers

private theorem conjLift_exists (E : IntermediateField ℚ AA) (j : E →ₐ[ℚ] AA) :
    ∃ σ : AA ≃ₐ[ℚ] AA, (∀ c : E, σ c = j c) ∧ (j = E.val → σ = 1) := by
  by_cases hj : j = E.val
  · subst j
    exact ⟨1,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨σ,hσ⟩ := series_extend E.val j
  exact ⟨σ,hσ,fun h => (hj h).elim⟩

/-- One extension per embedding, choosing the identity above the inclusion. -/
def conjLift (E : IntermediateField ℚ AA) (j : E →ₐ[ℚ] AA) : AA ≃ₐ[ℚ] AA :=
  (conjLift_exists E j).choose

theorem conjLift_apply (E : IntermediateField ℚ AA) (j : E →ₐ[ℚ] AA) (c : E) :
    conjLift E j c = j c := (conjLift_exists E j).choose_spec.1 c

theorem conjLift_val (E : IntermediateField ℚ AA) : conjLift E E.val = 1 :=
  (conjLift_exists E E.val).choose_spec.2 rfl

variable {K : IntermediateField ℚ AA}
    (s : (K →ₐ[ℚ] AA) → AA ≃ₐ[ℚ] AA) (hs : ∀ j (c : K), s j c = j c)

def conjSeries (r : PowerSeries AA) (j : K →ₐ[ℚ] AA) : PowerSeries AA :=
  PowerSeries.map (s j).toRingEquiv.toRingHom r

include hs in
theorem conjSeries_cover (r : PowerSeries AA) (hr : ∀ n, coeff n r ∈ K)
    (τ : AA ≃ₐ[ℚ] AA) :
    conjSeries s r (τ.toAlgHom.comp K.val) = PowerSeries.map τ.toRingEquiv.toRingHom r := by
  ext n
  rw [conjSeries, coeff_map, coeff_map]
  exact hs _ ⟨_,hr n⟩

include hs in
theorem conjSeries_stable (r : PowerSeries AA) (hr : ∀ n, coeff n r ∈ K) :
    SeriesStable (conjSeries s r) := by
  intro τ j
  refine ⟨τ.toAlgHom.comp j,?_⟩
  ext n
  simp only [conjSeries,coeff_map]
  exact (hs (τ.toAlgHom.comp j) ⟨_,hr n⟩).trans
    (congrArg τ (hs j ⟨_,hr n⟩).symm)

theorem conjSeries_coeff (r : PowerSeries AA) (hr : ∀ n, coeff n r ∈ K)
    (j : K →ₐ[ℚ] AA) (n : ℕ) :
    coeff n (conjSeries s r j) ∈ normalClosure ℚ K AA := by
  rw [conjSeries,coeff_map]
  exact ((s j).toAlgHom.comp K.val).fieldRange_le_normalClosure ⟨⟨_,hr n⟩,rfl⟩

variable {I : Type} [Fintype I] (d : I → K →ₐ[ℚ] AA)

def conjProduct (w : PowerSeries AA) := ∏ i, conjSeries s w (d i)

theorem conjProduct_coeff (w : PowerSeries AA) (hw : ∀ n, coeff n w ∈ K) :
    ∀ n, coeff n (conjProduct s d w) ∈ normalClosure ℚ K AA := by
  classical
  unfold conjProduct
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty =>
    intro n
    rw [Finset.prod_empty, coeff_one]
    split
    · exact one_mem _
    · exact zero_mem _
  | @insert i t hi ih =>
    intro n
    rw [Finset.prod_insert hi, coeff_mul]
    apply (normalClosure ℚ K AA).sum_mem
    intro a _
    exact mul_mem (conjSeries_coeff s w hw (d i) _) (ih _)

/-- The normal closure is finite if K is. Its embeddings suffice even
for products using different embeddings with arbitrary repetitions. -/
abbrev ConjIndex (K : IntermediateField ℚ AA) := (normalClosure ℚ K AA →ₐ[ℚ] AA)

theorem card_conjIndex (K : IntermediateField ℚ AA) [FiniteDimensional ℚ K] :
    Fintype.card (ConjIndex K) = finrank ℚ (normalClosure ℚ K AA) := by
  unfold ConjIndex
  rw [AlgHom.card]

theorem conjProduct_cover (w : PowerSeries AA) (hw : ∀ n, coeff n w ∈ K)
    (τ : AA ≃ₐ[ℚ] AA) :
    ∃ g : ConjIndex K, PowerSeries.map (conjLift (normalClosure ℚ K AA) g).toRingEquiv.toRingHom
        (conjProduct s d w) = PowerSeries.map τ.toRingEquiv.toRingHom (conjProduct s d w) :=
  ⟨τ.toAlgHom.comp (normalClosure ℚ K AA).val,
    conjSeries_cover _ (conjLift_apply _) _ (conjProduct_coeff s d w hw) τ⟩

def conjFamily (r w : PowerSeries AA) : (K →ₐ[ℚ] AA) ⊕ ConjIndex K → PowerSeries AA :=
  Sum.elim (conjSeries s r) (conjSeries (conjLift (normalClosure ℚ K AA)) (conjProduct s d w))

include hs in
theorem conjFamily_stable (r w : PowerSeries AA) (hr : ∀ n, coeff n r ∈ K)
    (hw : ∀ n, coeff n w ∈ K) : SeriesStable (conjFamily s d r w) := by
  intro τ j
  cases j with
  | inl j =>
    obtain ⟨i,hi⟩ := conjSeries_stable s hs r hr τ j
    exact ⟨Sum.inl i,hi⟩
  | inr j =>
    obtain ⟨i,hi⟩ := conjSeries_stable _ (conjLift_apply _) _ (conjProduct_coeff s d w hw) τ j
    exact ⟨Sum.inr i,hi⟩

theorem conjFamily_coeff (r w : PowerSeries AA) (hr : ∀ n, coeff n r ∈ K)
    (hw : ∀ n, coeff n w ∈ K) :
    ∀ j n, coeff n (conjFamily s d r w j) ∈ normalClosure ℚ K AA := by
  rintro (j|j) n
  · exact conjSeries_coeff s r hr j n
  · have h := conjSeries_coeff (conjLift _) _ (conjProduct_coeff s d w hw) j n
    rw [normalClosure_of_normal] at h
    exact h

include hs in
theorem RadicalDescent.of_conjFamily [FiniteDimensional ℚ K]
    (r w : PowerSeries AA) (hr : ∀ n, coeff n r ∈ K) (hw : ∀ n, coeff n w ∈ K)
    (l : ℝ) {A : Type} (b : Basis A ℚ K)
    (hl : 0 ≤ l) (hd : finrank ℚ K ≤ 24*B)
    (hb : ∀ ψ : K →+* ℂ, ∀ i, ‖ψ (b i)‖ ≤ Real.exp ((B:ℝ)^82*l))
    (hi : ∀ i, IsIntegral ℤ (b i)) :
    RadicalDescent (conjFamily s d r w) l :=
  RadicalDescent.of_normalClosure _ l K b hl hd hb hi
    (conjFamily_coeff s d r w hr hw) (conjFamily_stable s hs d r w hr hw)

#print axioms conjProduct_cover
#print axioms RadicalDescent.of_conjFamily
end
end Buchi.S4
