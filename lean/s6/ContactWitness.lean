import ContactSpace

open MvPolynomial
open Arithmetic.WittCoordinateVanishing
open Arithmetic.WittCoordinateVanishing.Buchi06
open Buchi.S9 Buchi.S10

namespace Buchi.S6
noncomputable section

local notation "A₉" => BuchiS8.A

variable {k Y Z : Type} [Field k] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z]

/-- Restrict ambient coefficient tests to the original 44-slot source. -/
def contactKernels (p : ℕ) (L : Fin 5 → MvPolynomial XY k →ₗ[k] Y)
    (i : Fin 5) : Submodule k (contactSpace k p) :=
  LinearMap.ker ((L i).domRestrict (contactSpace k p))

/-- Apply both rounds of §6 and pay for the exceptional second-energy
monomials only at the end. The support conclusions match §11's paper input. -/
theorem contact_exists (p : ℕ) [Fact p.Prime]
    (L : Fin 5 → MvPolynomial XY k →ₗ[k] Y) (T : Fin 5 → MvPolynomial XY k →ₗ[k] Z)
    (low saved cost : Fin 5 → ℕ)
    (hl : ∀ i, codim (contactKernels p L i) ≤ low i)
    (hs : ∀ i, saved i ≤ codim
      (before ⊤ (contactKernels p L) i ⊔ contactKernels p L i))
    (hc : ∀ i, stepCost (before (⨅ j, contactKernels p L j) (contactKernels p T) i)
      (contactKernels p T i) ≤ cost i)
    (hgap : (∑ i, low i) + (∑ i, cost i) + (badSet p).ncard <
      (contactSet p).ncard + ∑ i, saved i) :
    ∃ f : MvPolynomial XY k, f ≠ 0 ∧
      ExpCardCondition (baseWeight p) f (2*A₉*p^21) ∧
      ExpCardCondition (energy p) f (43*A₉*p^21/27) ∧
      (∀ u ∈ (rename slotEquiv f).support,
        1000*27*Finsupp.weight (secondEnergy p) u ≤ 824*43*A₉*p^21) ∧
      (∀ i, L i f = 0) ∧ ∀ i, T i f = 0 := by
  rw [← contact_finrank k p] at hgap
  obtain ⟨f,hf,hlf,htf,he⟩ := rank_witness_extra (contactKernels p L)
    (contactKernels p T) low saved cost hl hs hc (contactCut k p) _
    (contact_codim k p) hgap
  obtain ⟨hd,hen⟩ := (contact_mem k p f.val).mp f.property
  exact ⟨f.val,fun h => hf (Subtype.ext h),hd,hen,(contact_cut_iff k p f).mp he,hlf,htf⟩

end
end Buchi.S6
