import RankRows
import RawReindex
import SecondDegree

open Module MvPolynomial
open Arithmetic.WittCoordinateVanishing
open Arithmetic.WittCoordinateVanishing.Buchi06
open Buchi.S9 Buchi.S10

namespace Buchi.S6
noncomputable section

local notation "A₉" => BuchiS8.A

/-- The 44-slot source of §6 before dropping the high second-energy tail. -/
def contactSet (p : ℕ) : Set (XY →₀ ℕ) :=
  {a | Finsupp.weight (baseWeight p) a ≤ 2*A₉*p^21 ∧
       Finsupp.weight (energy p) a ≤ 43*A₉*p^21/27}

/-- Only exponents present in the source can incur a new condition. -/
def badSet (p : ℕ) : Set (XY →₀ ℕ) :=
  {a | a ∈ contactSet p ∧
       824*43*A₉*p^21 < 1000*27*Finsupp.weight (secondEnergy p) (a.mapDomain slotEquiv)}

theorem contact_finite (p : ℕ) [hp : Fact p.Prime] : (contactSet p).Finite :=
  (Finsupp.finite_of_nat_weight_le (baseWeight p)
    (fun i => pow_ne_zero i.1.2 hp.out.ne_zero) (2*A₉*p^21)).subset (fun _ ha => ha.1)

theorem bad_finite (p : ℕ) [Fact p.Prime] : (badSet p).Finite :=
  (contact_finite p).subset (fun _ ha => ha.1)

variable (k : Type) [Field k] (p : ℕ)

def contactSpace : Submodule k (MvPolynomial XY k) :=
  restrictSupport k (contactSet p)

instance contactSpace_finite [Fact p.Prime] : FiniteDimensional k (contactSpace k p) := by
  have := (contact_finite p).to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport k (contactSet p))

theorem contact_finrank : finrank k (contactSpace k p) = (contactSet p).ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport k (contactSet p))

theorem contact_mem (f : MvPolynomial XY k) :
    f ∈ contactSpace k p ↔ ExpCardCondition (baseWeight p) f (2*A₉*p^21) ∧
      ExpCardCondition (energy p) f (43*A₉*p^21/27) := by
  rw [contactSpace, mem_restrictSupport_iff]
  exact ⟨fun h => ⟨fun a ha => (h ha).1, fun a ha => (h ha).2⟩,
    fun h a ha => ⟨h.1 a ha, h.2 a ha⟩⟩

def badCoeffs : contactSpace k p →ₗ[k] (badSet p → k) :=
  LinearMap.pi (fun a : badSet p => (lcoeff k a.val).domRestrict (contactSpace k p))

def contactCut : Submodule k (contactSpace k p) :=
  LinearMap.ker (badCoeffs k p)

theorem contact_codim [Fact p.Prime] : codim (contactCut k p) ≤ (badSet p).ncard := by
  let := (bad_finite p).fintype
  apply low_cap (badCoeffs k p)
  apply (Submodule.finrank_le _).trans
  rw [Module.finrank_pi, ← Nat.card_eq_fintype_card]
  exact le_rfl

/-- The coordinate kernel is exactly the support condition in the format
used by the second substitution and by §11, after renaming the slots. -/
theorem contact_cut_iff (f : contactSpace k p) :
    f ∈ contactCut k p ↔ ∀ u ∈ (rename slotEquiv f.val).support,
      1000*27*Finsupp.weight (secondEnergy p) u ≤ 824*43*A₉*p^21 := by
  rw [contactCut, LinearMap.mem_ker]
  constructor
  · intro hf u hu
    obtain ⟨a,rfl,ha⟩ := coeff_rename_ne_zero slotEquiv f.val u (mem_support_iff.mp hu)
    by_contra! he
    have hs := (contact_mem k p f.val).mp f.property
    have hu := MvPolynomial.mem_support_iff.mpr ha
    exact ha (congrFun hf ⟨a,⟨hs.1 a hu, hs.2 a hu⟩,he⟩)
  · intro hf
    funext a
    change f.val.coeff a.val = 0
    by_contra hn
    have hu : a.val.mapDomain slotEquiv ∈ (rename slotEquiv f.val).support := by
      rw [MvPolynomial.mem_support_iff, coeff_rename_mapDomain _ slotEquiv.injective]
      exact hn
    exact (not_lt_of_ge (hf _ hu)) a.property.2

end
end Buchi.S6
