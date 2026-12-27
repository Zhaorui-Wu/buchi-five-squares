import Quadratic
open AlgebraicFunctionFields.V Module

namespace Buchi.S4
variable {k F E : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F] [Field E] [Algebra k E] [submoduleInProof_4 k E]
  (m : EncPrimrecCondition k F k E)

/-- Algebraic data of a quadratic layer. No genus, unramifiedness or dimension
    of any Riemann--Roch space is assumed. -/
structure Layer (u : E) (f : F) (H : Dv k F) where
  nonzero : u ≠ 0
  sq : u*u = m.φ f
  deg : m.asIdealEqP = 2
  half : ∀ P : valuationSubringInProof k F, H P = P.valuationIdentity f / 2
  basis : (F × F) ≃ₗ[k] E
  decomp : ∀ a b, basis (a,b) = m.φ a + u * m.φ b
  conj : E ≃ₐ[k] E
  fix : ∀ a, conj (m.φ a) = m.φ a
  neg : conj u = -u

variable {m} {u : E} {f : F} {H : Dv k F}

theorem splitSpace (A : Layer m u f H) (D : Dv k F) (a b : F) :
    A.basis (a,b) ∈ pImpl (m.pull D) ↔ a ∈ pImpl D ∧ b ∈ pImpl (D+H) := by
  rw [A.decomp, ← m.pullIff_4 D a, ← oddPart m D H u f A.nonzero A.sq A.half b]
  let W := pImpl (m.pull D)
  have half (z : E) (hz : z + z ∈ W) : z ∈ W := by
    have h := W.smul_mem ((2:k)⁻¹) hz
    rwa [← two_smul k, inv_smul_smul₀ (by norm_num : (2:k) ≠ 0)] at h
  refine ⟨fun h => ?_, fun h => W.add_mem h.1 h.2⟩
  have hx := stable m D A.conj A.fix h
  rw [map_add, map_mul, A.fix, A.fix, A.neg, neg_mul] at hx
  exact ⟨half _ (by convert W.add_mem h hx using 1; abel),
         half _ (by convert W.sub_mem h hx using 1; abel)⟩

theorem splitRank (A : Layer m u f H) (D : Dv k F) :
    canonicalHeights_2 (m.pull D) =
      canonicalHeights_2 D + canonicalHeights_2 (D+H) := by
  let g : (pImpl D × pImpl (D+H)) →ₗ[k] pImpl (m.pull D) :=
    { toFun := fun p => ⟨A.basis (p.1,p.2), (splitSpace A D _ _).2 ⟨p.1.2,p.2.2⟩⟩
      map_add' := fun p q => Subtype.ext (A.basis.map_add (p.1,p.2) (q.1,q.2))
      map_smul' := fun c p => Subtype.ext (A.basis.map_smul c (p.1,p.2)) }
  have bij : Function.Bijective g := by
    constructor
    · intro p q he
      have he' : A.basis (p.1,p.2) = A.basis (q.1,q.2) := congrArg Subtype.val he
      have he'' := A.basis.injective he'
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he'')) (Subtype.ext (congrArg Prod.snd he''))
    · rintro ⟨z,hz⟩
      obtain ⟨⟨a,b⟩,he⟩ := A.basis.surjective z
      subst z
      obtain ⟨ha,hb⟩ := (splitSpace A D a b).1 hz
      exact ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl⟩
  unfold canonicalHeights_2
  rw [← (LinearEquiv.ofBijective g bij).finrank_eq, finrank_prod]

theorem quadraticGenus (A : Layer m u f H) :
    (genusImpl k E : ℤ) = 2 * (genusImpl k F : ℤ) - 1 - H.degree := by
  obtain ⟨N,h⟩ := genusGenus (k := k) (F := F)
  obtain ⟨M,g⟩ := genusGenus (k := k) (F := E)
  obtain ⟨P⟩ : Nonempty (valuationSubringInProof k F) := inferInstance
  let d := max 0 (max M (max N (N-H.degree)))
  let D : Dv k F := Finsupp.single P d
  have hd : D.degree = d := Finsupp.degree_single P d
  have big : N ≤ D.degree ∧ N ≤ (D+H).degree ∧ M ≤ (m.pull D).degree := by
    rw [map_add, m.pullEqDegree, A.deg, hd]
    unfold d
    omega
  have hg := g _ big.2.2
  have h₁ := h _ big.1
  have h₂ := h _ big.2.1
  rw [map_add] at h₂
  rw [splitRank A, m.pullEqDegree, A.deg] at hg
  omega

#print axioms quadraticGenus
end Buchi.S4
