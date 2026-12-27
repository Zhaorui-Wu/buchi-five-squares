import Mathlib
import BranchRRJet
import FourLocalDet

/-! A contact between the plane germ (x,y,z) and a branch in the exact
divisor S, up to a unit on either side. Orders are measured on the
source branch. -/
open AlgebraicFunctionFields.V Module PowerSeries
namespace Buchi.S2
open FourBranch
noncomputable section
variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]
    {S : Dv k F}

def RRMatch (f g h : pImpl S) (p : valuationSubringInProof k F)
    (ι : F →ₐ[k] LaurentSeries k) (ho : ∀ a ≠ 0, (ι a).order = p.valuationIdentity a)
    (x y z τ : k⟦X⟧) (e : ℕ) : Prop :=
  τ.constantCoeff = 0 ∧ ∃ u θ : k⟦X⟧, u.constantCoeff ≠ 0 ∧ θ.constantCoeff ≠ 0 ∧
    Van (u * rrGerm S p ι ho f - θ * (x.subst τ : k⟦X⟧)) e ∧
    Van (u * rrGerm S p ι ho g - θ * (y.subst τ : k⟦X⟧)) e ∧
    Van (u * rrGerm S p ι ho h - θ * (z.subst τ : k⟦X⟧)) e

def RRLocal (S : Dv k F) (f g h : F) (Q : MvPolynomial (Fin 3) k) : Prop :=
  ∀ (hm : f ∈ pImpl S) (hn : g ∈ pImpl S) (hh : h ∈ pImpl S)
    {I : Type} [Fintype I] (p : I → valuationSubringInProof k F), Function.Injective p →
    ∀ (ι : I → F →ₐ[k] LaurentSeries k)
      (ho : ∀ i a, a ≠ 0 → (ι i a).order = (p i).valuationIdentity a)
      (x y z : k⟦X⟧) (τ : I → k⟦X⟧) (e : I → ℕ),
    (∀ i, RRMatch (S:=S) ⟨f,hm⟩ ⟨g,hn⟩ ⟨h,hh⟩ (p i) (ι i) (ho i) x y z (τ i) (e i)) →
    ((∑ i, e i : ℕ) : ℕ∞) ≤ PowerSeries.order (MvPolynomial.aeval ![x,y,z] Q)

end
end Buchi.S2
