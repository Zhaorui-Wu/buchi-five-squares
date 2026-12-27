import ParamOrbit
import ParamProjectPush

open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S2 Buchi.S2.FourBranch
open scoped Classical
namespace Buchi.S3.Param
noncomputable section
local notation "KA" => AlgebraicNumbers

/-- Above the one-orbit boundary, the rows used for the plane pushforward
are rescaled conjugates. Multiplicities are those of the actual branches. -/
def GaloisRows {ι : Type} (P : ι → FourBranch KA) (y : Fin 5 → KA) : Prop :=
  ∀ i, mult P i ≠ 0 → ∃ σ : KA ≃ₐ[ℚ] KA, Lift P (RingHom.id KA) (σ ∘ y) i

private theorem two_embeddings {L : Type} [Field L] [CharZero L] [FiniteDimensional ℚ L]
    (hd : Module.finrank ℚ L ≤ 2) (e : L →ₐ[ℚ] KA) (τ : L →+* L)
    (fix : ∀ v, τ v = v → ∃ q : ℚ, (q:L) = v) (σ : KA ≃ₐ[ℚ] KA) :
    (∀ x, σ (e x) = e x) ∨ (∀ x, σ (e x) = e (τ x)) := by
  classical
  by_cases he : e.comp τ.toRatAlgHom = e
  · left
    intro x
    obtain ⟨q,rfl⟩ := fix x (e.injective (DFunLike.congr_fun he x))
    simp
  let f := σ.toAlgHom.comp e
  by_cases h : f = e
  · exact Or.inl (fun x => DFunLike.congr_fun h x)
  by_cases h' : f = e.comp τ.toRatAlgHom
  · exact Or.inr (fun x => DFunLike.congr_fun h' x)
  have hcard := Finset.card_le_univ ({f, e.comp τ.toRatAlgHom, e} : Finset (L →ₐ[ℚ] KA))
  rw [Finset.card_insert_of_notMem (by simp [h,h']),
    Finset.card_insert_of_notMem (by simp [he]), Finset.card_singleton,
    AlgHom.card ℚ L KA] at hcard
  omega

variable {ι : Type} [Fintype ι] {P : ι → FourBranch KA}

/-- A hypothetical small field containing the row gives a two-valued
orbit over that field. The branch exclusion then rules it out. -/
theorem contact_of_rows (z : KA) {y : Fin 5 → KA}
    (hd : 0 < degree P) (hm : Degree P (degree P)) (ho : GaloisRows P y)
    (hp : PlanePush P (RingHom.id KA)) : ContactInput z y := by
  intro w hw hdim
  let _ : FiniteDimensional ℚ (poleField z) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  obtain ⟨τ,hinv,hfix⟩ := small_involution (poleField z) hdim
  let e := (poleField z).val
  have hO : Orbit P e.toRingHom τ w := by
    intro i hi
    obtain ⟨σ,c,hc,he⟩ := ho i hi
    have he' (j : Fin 5) : residue P i j = c * σ (e (w j)) := by
      change residue P i j = c * σ (w j : KA)
      rw [hw]
      exact he j
    rcases two_embeddings hdim e τ hfix σ with h | h
    · exact Or.inl ⟨c,hc,fun j => (he' j).trans (congrArg (c * ·) (h _))⟩
    · exact Or.inr ⟨c,hc,fun j => (he' j).trans (congrArg (c * ·) (h _))⟩
  have hpush : PlanePush P e.toRingHom := by
    apply push_descend hp
    intro i hi
    rcases hO i hi with h | h
    · exact ⟨w,h⟩
    · exact ⟨τ ∘ w,h⟩
  exact (branch_exclude hinv hfix hd hm hO hpush).elim

#print axioms contact_of_rows
end
end Buchi.S3.Param
