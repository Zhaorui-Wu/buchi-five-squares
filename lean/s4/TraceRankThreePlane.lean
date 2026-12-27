import TraceRankThreeSpan

open IntermediateField Module Polynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} {K F : Type} [Field K] [Algebra E K]
  [Field F] [Algebra AA F] {a y f g : F} {m n : ℕ}

/-- An affine dependence of the two sections forces dependence of
their polynomial numerators and the constant numerator Δ. -/
theorem section_not_affine (ht : Transcendental AA a) (hn : 0 < n)
    (b : Basis (Fin n) AA⟮a⟯ F) (hb : ∀ i, b i = y^i.val)
    (φ : K →ₐ[E] AA) (Δ : Polynomial E) (N₂ N : Fin n → Polynomial E)
    (he₂ : aeval a (Δ.map E.val.toRingHom) * g =
      ∑ i, aeval a ((N₂ i).map E.val.toRingHom) * y^i.val)
    (he : aeval a (Δ.map E.val.toRingHom) * f =
      ∑ i, aeval a ((N i).map E.val.toRingHom) * y^i.val)
    (hout : coeffVector K m N ∉ Submodule.span K
      {coeffVector K m N₂,constantVector K m n Δ}) :
    ∀ c d : AA, f ≠ algebraMap AA F c * g + algebraMap AA F d := by
  intro c d hf
  let U (i : Fin n) : Polynomial E := if i.val = 0 then Δ else 0
  have hconst : ∑ i, aeval a ((U i).map E.val.toRingHom) * y^i.val =
      aeval a (Δ.map E.val.toRingHom) := by
    rw [Finset.sum_eq_single (⟨0,hn⟩ : Fin n)]
    · simp [U]
    · intro j _ hj
      have hj' : j.val ≠ 0 := fun hz => hj (Fin.ext hz)
      simp [U,hj']
    · simp
  have hs : ∑ i, aeval a ((N i).map E.val.toRingHom) * y^i.val =
      ∑ i, aeval a (Polynomial.C c * (N₂ i).map E.val.toRingHom +
        Polynomial.C d * (U i).map E.val.toRingHom) * y^i.val := by
    rw [← he,hf,mul_add,mul_left_comm,he₂,mul_comm _ (algebraMap AA F d)]
    simp only [map_add,map_mul,aeval_C,add_mul,mul_assoc,Finset.sum_add_distrib,
      ← Finset.mul_sum,hconst]
  have hu := power_unique ht b hb _ _ hs
  apply hout
  apply span_pair_of_extend φ.toRingHom _ _ _ c d
  intro j
  change φ (algebraMap E K ((N j.1).coeff j.2.val)) =
    c * φ (algebraMap E K ((N₂ j.1).coeff j.2.val)) +
      d * φ (algebraMap E K ((U j.1).coeff j.2.val))
  rw [φ.commutes,φ.commutes,φ.commutes]
  have hc := congrArg (fun p : Polynomial AA => p.coeff j.2.val) (hu j.1)
  simp only [coeff_map,coeff_add,coeff_C_mul] at hc
  exact hc

#print axioms section_not_affine
end Buchi.S4.Window.NF.RR
