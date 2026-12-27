import TraceFromRRNumerator

open Module Polynomial MordellPlaneCurves.AbcStatement MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} [NumberField E]
  {K I : Type} [Field K] [NumberField K] [Algebra E K] [IsGalois E K] [Fintype I]
  {m n : ℕ} {l : ℝ}

def coeffVector (K : Type) [Field K] [Algebra E K] (m : ℕ)
    (N : Fin n → Polynomial E) (j : Fin n × Fin (m+1)) : K :=
  algebraMap E K ((N j.1).coeff j.2.val)

/-- Pick the coefficient vector outside the previous Riemann–Roch space.
For L(2q) the excluded space is the constants; for L(3q) it is L(2q). -/
theorem chooseNumerator (A : Matrix I (Fin n × Fin (m+1)) K)
    (hm : m = 4*B^2+8) (hn : n ≤ B) (hl : 1 ≤ l)
    (hA : ∀ i j, absoluteLogHeight (A i j) ≤ (B:ℝ)^14*l) (hs : Stable E A)
    (W : Submodule K (Fin n × Fin (m+1) → K))
    (hd : finrank K W < finrank K (solutions A)) :
    ∃ N : Fin n → Polynomial E, NumeratorData N l ∧
      A.mulVec (coeffVector K m N) = 0 ∧ coeffVector K m N ∉ W := by
  obtain ⟨b,N,hb,hN⟩ := numeratorBasis A hm hn hl hA hs
  have he : ∃ t, (b t).val ∉ W := by
    by_contra! h
    have hw : W.comap (solutions A).subtype = ⊤ :=
      (Submodule.eq_top_iff_forall_basis_mem b).mpr h
    apply hd.not_ge
    apply Submodule.finrank_mono
    intro x hx
    change (⟨x,hx⟩ : solutions A) ∈ W.comap (solutions A).subtype
    rw [hw]
    exact Submodule.mem_top
  obtain ⟨t,ht⟩ := he
  have hx : coeffVector K m (N t) = (b t).val := funext fun j => hb t j.1 j.2
  exact ⟨N t,hN t,by rw [hx]; exact (b t).property,by rwa [hx]⟩

#print axioms chooseNumerator
end Buchi.S4.Window.NF.RR
