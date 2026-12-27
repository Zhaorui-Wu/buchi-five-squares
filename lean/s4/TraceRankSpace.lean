import TraceRankCover
import TraceRankAway

open AlgebraicFunctionFields.V Polynomial MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} {K F I : Type} [Field K] [Algebra E K]
  [Field F] [Algebra AA F] [submoduleInProof_4 AA F] {a y f : F} {m n r : ℕ}
  {q : valuationSubringInProof AA F} {Δ : Polynomial E}
  {φ : K →ₐ[E] AA} {b : I → Row K}

/-- Reverse direction: all vanishing conditions together imply membership
in the Riemann–Roch space; no test is needed at other finite places. -/
theorem Covers.mem (hc : Covers b φ a y q r m n Δ)
    (he : ∀ i, 0 < (b i).e) (hy : y ∈ pImpl (natDegreeBound AA a)⁻)
    (hΔ : aeval a (Δ.map E.val.toRingHom) ≠ 0)
    (N : Fin n → Polynomial E) (hN : ∀ i, (N i).natDegree ≤ m)
    (hEq : aeval a (Δ.map E.val.toRingHom) * f =
      ∑ i, aeval a ((N i).map E.val.toRingHom) * y^i.val)
    (hd : ∀ i, PowerSeries.X ^ (b i).order ∣ (b i).expand m N) :
    f ∈ pImpl (Finsupp.single q (r:ℤ)) := by
  by_cases hf : f = 0
  · rw [hf]; exact Submodule.zero_mem _
  rw [valuationIdentityIff_3 hf]
  intro P
  by_cases hbad : P.valuationIdentity a < 0 ∨
      0 < P.valuationIdentity (aeval a (Δ.map E.val.toRingHom))
  · obtain ⟨i,hi⟩ := hc P hbad
    exact hi.bound (he i) hf hΔ (fun i => (N i).map E.val.toRingHom)
      (fun i => natDegree_map_le.trans (hN i)) hEq (extend_dvd φ N hd i)
  push Not at hbad
  have hy' := poleOrderIff.mp hy P
  rw [min_eq_right hbad.1] at hy'
  have hu := ordinary_regular hbad.1 hy' hf hΔ hbad.2
    (fun i => (N i).map E.val.toRingHom) hEq
  by_cases hp : P = q
  · subst P; rw [Finsupp.single_eq_same]; omega
  · simpa [hp] using hu

#print axioms Covers.mem
end Buchi.S4.Window.NF.RR
