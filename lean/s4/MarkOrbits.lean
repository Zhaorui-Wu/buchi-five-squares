import MarkCopies
import ConjugateProduct
import TransportPlane

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Buchi.S3
local notation "Gal" => (AA ≃ₐ[ℚ] AA)
local notation "PS" => PowerSeries AA
local notation "liftPS" => HahnSeries.ofPowerSeries ℤ AA
variable {e : D →ₐ[AA] LaurentSeries AA}
  (h : PointedPlane P x z u v) (he : PhysicalChart x z u v e)
  {K : IntermediateField ℚ AA}

theorem poleLabels {J : Type} [Fintype J] [Nonempty J] (M : J → Mark AA D) :
    ∃ (I : Type) (_ : Fintype I) (d : I → J) (_ : I),
      Function.Injective (fun i => (M (d i)).q) ∧
      ∀ j, ∃ l, (M (d l)).q = (M j).q := by
  classical
  let f := fun j => (M j).q
  let I := Set.range f
  choose d hd using (fun i : I => i.property)
  refine ⟨I,inferInstance,d,⟨_,Set.mem_range_self (Classical.arbitrary J)⟩,?_,?_⟩
  · intro i j heq
    exact Subtype.ext ((hd i).symm.trans (heq.trans (hd j)))
  · exact fun j => ⟨⟨_,Set.mem_range_self j⟩,hd ⟨_,Set.mem_range_self j⟩⟩

include h he in
theorem copies_perm {m : Mark AA D} {r w : PS} (ht : TwoRoots e m r w)
    (s : (K →ₐ[ℚ] AA) → Gal) (hs : ∀ j (c : K), s j c = j c)
    (hr : ∀ n, PowerSeries.coeff n r ∈ K) (ha : m.a ∈ K) (σ : Gal) :
    let M := fun j => he.markConj h m (s j)
    ∃ τ : (K →ₐ[ℚ] AA) → (K →ₐ[ℚ] AA),
      (∀ j j', (M (τ j)).q = (M (τ j')).q → (M j).q = (M j').q) ∧
      ∀ j, σ (M j).a = (M (τ j)).a ∧
        conjSeries s r (τ j) = PowerSeries.map σ.toRingEquiv.toRingHom (conjSeries s r j) := by
  let τ := fun j : K →ₐ[ℚ] AA => σ.toAlgHom.comp j
  let M := fun j => he.markConj h m (s j)
  have hf (j) : TwoRoots e (M j) (conjSeries s r j) (conjSeries s w j) := ht.conj h he (s j)
  exact ⟨τ,he.copies_q h hf σ τ (copies_act s hs hr σ),fun j =>
    ⟨(congrArg σ (hs j ⟨_,ha⟩)).trans (hs (τ j) ⟨_,ha⟩).symm,copies_act s hs hr σ j⟩⟩

#print axioms copies_perm
#print axioms poleLabels
end
end Buchi.S4
