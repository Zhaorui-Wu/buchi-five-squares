import Layer
import GenusBridge

open AlgebraicFunctionFields.V Module
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4
variable {k F E : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F] [Field E] [Algebra k E] [submoduleInProof_4 k E]
  {m : EncPrimrecCondition k F k E} {u : E} {f : F} {H : Dv k F}

theorem parityDefect (A : Layer m u f H) : H + H ≤ natDegreeBound k f := by
  intro P
  rw [Finsupp.add_apply, A.half, valuationIdentityIdentity_3]
  omega

theorem genusMonotone (A : Layer m u f H) (hg : 1 ≤ genusImpl k F) :
    genusImpl k F ≤ genusImpl k E := by
  have h : H.degree ≤ 0 := by
    by_contra! hp
    have hge : (natDegreeBound k f).degree ≤ (H+H).degree := by
      rw [pderivLeTotalDegree, map_add]
      omega
    have hh := congrArg Finsupp.degree (dEqE_4 (parityDefect A) hge)
    rw [map_add, pderivLeTotalDegree] at hh
    omega
  have := quadraticGenus A
  omega

theorem evenGenus (A : Layer m u f H)
    (he : ∀ P : valuationSubringInProof k F, P.valuationIdentity f % 2 = 0)
    (hg : genusImpl k F = 1) : genusImpl k E = 1 := by
  have heq : H+H = natDegreeBound k f := by
    ext P
    rw [Finsupp.add_apply, A.half, valuationIdentityIdentity_3]
    have := he P
    omega
  have h := congrArg Finsupp.degree heq
  rw [map_add, pderivLeTotalDegree] at h
  have := quadraticGenus A
  omega

theorem oddGenus (A : Layer m u f H) (hg : 1 ≤ genusImpl k F)
    (P : valuationSubringInProof k F) (hp : P.valuationIdentity f % 2 = 1) :
    2 ≤ genusImpl k E := by
  have hd : H.degree < 0 := by
    by_contra! h
    have hge : (natDegreeBound k f).degree ≤ (H+H).degree := by
      rw [pderivLeTotalDegree, map_add]
      omega
    have heq := DFunLike.congr_fun (dEqE_4 (parityDefect A) hge) P
    rw [Finsupp.add_apply, A.half, valuationIdentityIdentity_3] at heq
    omega
  have := quadraticGenus A
  omega

theorem toPublic {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    [submoduleInProof_4 AlgebraicNumbers Ω] (hg : 2 ≤ genusImpl AlgebraicNumbers Ω) :
    ∃ g, 2 ≤ g ∧ Genus Ω g := ⟨_, hg, publicGenus⟩

#print axioms oddGenus
#print axioms evenGenus
#print axioms genusMonotone
#print axioms toPublic
end Buchi.S4
