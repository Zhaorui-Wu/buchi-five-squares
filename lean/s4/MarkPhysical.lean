import MarkPhysicalGerm
import PlaneImplicit

open IntermediateField MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4.Window
noncomputable section
local notation "K" => AlgebraicNumbers

/-- The original smooth integral point gives a rational expansion of
    both generators in a single embedding of the geometric function
    field. The local parameter is the second coordinate minus z. -/
theorem markPhysical {R : Type} [Field R] [Algebra K R]
    (F : MvPolynomial (Fin 2) ℤ) (x z : ℤ)
    (he : eval ![x,z] F = 0) (hd : eval ![x,z] (pderiv 0 F) ≠ 0)
    (hi : Irreducible (map (algebraMap ℤ K) F)) (a r : R)
    (ha : Transcendental K a) (hgen : K⟮a,r⟯ = ⊤)
    (hr : aeval ![a,r] (map (algebraMap ℤ K) F) = 0) :
    ∃ (ι : R →+* LaurentSeries K) (s : PowerSeries ℚ),
      (∀ c : K, ι (algebraMap K R c) = HahnSeries.C c) ∧
      ι a = rationalGerm s ∧ s.constantCoeff = x ∧
      ι r = rationalGerm (PowerSeries.C (z:ℚ)+PowerSeries.X) := by
  obtain ⟨s,hx,hs⟩ := plane_implicit F x z he hd
  obtain ⟨ι,hι,ha',hr'⟩ := markPhysicalGerm F hi a r ha hgen hr s z hs
  exact ⟨ι,s,hι,ha',hx,hr'⟩

#print axioms markPhysical
end
end Buchi.S4.Window
