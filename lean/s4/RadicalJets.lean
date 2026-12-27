import RadicalDescent

open PowerSeries IntermediateField Module Buchi.S4.Window
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {T : Type} {w : T → PowerSeries AA}

/-- The prefixes distinguish values, not indices: repetitions in a
    list of radical germs do not matter. -/
def JetsSeparate (w : T → PowerSeries AA) (N : ℕ) : Prop :=
  ∀ i j, (∀ n < N, coeff n (w i) = coeff n (w j)) → w i = w j

theorem finite_jets_separate [Finite T] (w : T → PowerSeries AA) :
    ∃ N, JetsSeparate w N := by
  classical
  let _ := Fintype.ofFinite T
  have h (p : T × T) : ∃ n, coeff n (w p.1) = coeff n (w p.2) → w p.1 = w p.2 := by
    by_contra! hn
    exact (hn 0).2 (PowerSeries.ext (fun n => (hn n).1))
  choose n hn using h
  refine ⟨Finset.univ.sup n+1,fun i j he => hn (i,j) (he _ ?_)⟩
  exact Nat.lt_succ_of_le (Finset.le_sup (f := n) (Finset.mem_univ (i,j)))

/-- The coefficient field of a single germ can be recovered from its
    own separating prefix, not just from all prefixes in the orbit. -/
theorem SeriesStable.coeff_mem_of_jet (hs : SeriesStable w)
    (E : IntermediateField ℚ AA) (j : T) (N : ℕ)
    (hsep : ∀ i, (∀ n < N, coeff n (w i) = coeff n (w j)) → w i = w j)
    (hc : ∀ n < N, coeff n (w j) ∈ E) (m : ℕ) : coeff m (w j) ∈ E := by
  have h : coeff m (w j) ∈ Set.range (algebraMap E AA) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    obtain ⟨i,hi⟩ := hs (σ.restrictScalars ℚ) j
    have eq (n) : coeff n (w i) = σ (coeff n (w j)) := by
      rw [hi,coeff_map]
      rfl
    have hij : w i = w j := by
      apply hsep i
      intro n hn
      rw [eq]
      exact σ.commutes (⟨_,hc n hn⟩ : E)
    exact (eq m).symm.trans (congrArg (coeff m) hij)
  obtain ⟨x,hx⟩ := h
  rw [← hx]
  exact x.2

def jetsField (w : T → PowerSeries AA) (N : ℕ) : IntermediateField ℚ AA :=
  adjoin ℚ (Set.range (fun p : T × Fin N => coeff p.2.val (w p.1)))

theorem jetsField_mem (w : T → PowerSeries AA) (N : ℕ) (j : T) (n : ℕ) (hn : n < N) :
    coeff n (w j) ∈ jetsField w N := subset_adjoin _ _ ⟨(j,⟨n,hn⟩),rfl⟩

theorem jetsField_finite [Finite T] (w : T → PowerSeries AA) (N : ℕ) :
    FiniteDimensional ℚ (jetsField w N) := by
  apply IntermediateField.finiteDimensional_adjoin
  exact fun x _ => Algebra.IsIntegral.isIntegral x

theorem SeriesStable.jetsField_eq (hs : SeriesStable w) {N : ℕ} (hsep : JetsSeparate w N) :
    jetsField w N = adjoin ℚ (⋃ i, Set.range (fun n => coeff n (w i))) := by
  refine le_antisymm (adjoin_le_iff.mpr ?_) (adjoin_le_iff.mpr ?_)
  · rintro _ ⟨⟨j,n⟩,rfl⟩
    exact subset_adjoin _ _ (Set.mem_iUnion.mpr ⟨j,n.val,rfl⟩)
  · intro x hx
    obtain ⟨j,n,rfl⟩ := Set.mem_iUnion.mp hx
    exact hs.coeff_mem_of_jet _ j N (fun i => hsep i j) (jetsField_mem w N j) n

theorem SeriesStable.finite_jets [Finite T] (hs : SeriesStable w) :
    ∃ N, JetsSeparate w N ∧ FiniteDimensional ℚ (jetsField w N) ∧
      jetsField w N = adjoin ℚ (⋃ i, Set.range (fun n => coeff n (w i))) := by
  obtain ⟨N,hN⟩ := finite_jets_separate w
  exact ⟨N,hN,jetsField_finite w N,hs.jetsField_eq hN⟩

theorem RadicalDescent.of_jets (w : T → PowerSeries AA) (l : ℝ)
    (E : Type) [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    {I : Type} [Fintype I] (b : Basis I ℚ E) (e : E →ₐ[ℚ] AA)
    (hd : finrank ℚ E ≤ Nat.factorial (24*B))
    (hb : ∀ ψ : E →+* ℂ, ∀ j, ‖ψ (b j)‖ ≤ Real.exp (24*(B:ℝ)^83*l))
    (hi : ∀ j, IsIntegral ℤ (b j))
    {N : ℕ} (hsep : JetsSeparate w N)
    (hc : ∀ j n, n < N → coeff n (w j) ∈ Set.range e) (hs : SeriesStable w) :
    RadicalDescent w l :=
  of_coefficients w l E b e hd hb hi
    (fun j => hs.coeff_mem_of_jet e.fieldRange j N (fun i => hsep i j) (hc j)) hs

#print axioms SeriesStable.finite_jets
#print axioms RadicalDescent.of_jets
end
end Buchi.S4
