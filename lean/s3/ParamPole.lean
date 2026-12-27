import ParamDescent
import FourInvolution

open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S2
open scoped Classical
namespace Buchi.S3.Param
noncomputable section
local notation "KA" => AlgebraicNumbers

abbrev poleField (z : KA) := IntermediateField.adjoin ℚ ({z} : Set KA)

/-- Only the two geometric restriction statements for a possible small
orbit are inputs. We use coordinates normalized at a nonvanishing entry. -/
def ContactInput (z : KA) (y : Fin 5 → KA) : Prop :=
  ∀ (w : Fin 5 → poleField z), (∀ i, (w i : KA) = y i) →
    Module.finrank ℚ (poleField z) ≤ 2 →
    ((w 1)^2 - (w 0)^2 = 0 → SingletonRestrictions w) ∧
    ((w 1)^2 - (w 0)^2 ≠ 0 → ∀ τ : poleField z →+* poleField z,
      Function.Involutive τ → (∀ v, τ v = v → ∃ q : ℚ, (q : poleField z) = v) →
        WindowRestrictions τ w)

/-- Separation descends all five coordinates to the very same field;
no choice of quadratic model or conjugation is assumed. -/
theorem poleDegree (z : KA) (y : Fin 5 → KA)
    (hn : ∃ i, y i ≠ 0)
    (hy : ∀ i, y i ^ 2 = y 0 ^ 2 + i.val * (y 1 ^ 2 - y 0 ^ 2))
    (hsep : ∀ σ : KA ≃ₐ[ℚ] KA, σ z = z → ∀ i, σ (y i) = y i)
    (hc : ContactInput z y) : 3 ≤ (minpoly ℚ z).natDegree := by
  by_contra! h
  have hi : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  let _ : FiniteDimensional ℚ (poleField z) := IntermediateField.adjoin.finiteDimensional hi
  have hdim : Module.finrank ℚ (poleField z) ≤ 2 := by
    rw [poleField, IntermediateField.adjoin.finrank hi]
    omega
  let w : Fin 5 → poleField z := fun i => ⟨y i, separated_mem z (y i) (fun σ hs => hsep σ hs i)⟩
  obtain ⟨τ,hinv,hfix⟩ := small_involution (poleField z) hdim
  obtain ⟨hs,hr⟩ := hc w (fun _ => rfl) hdim
  refine four_coordinates_exclude τ hinv hfix (w 0 ^ 2) (w 1 ^ 2 - w 0 ^ 2)
    w ?_ ?_ hs (fun hB => hr hB τ hinv hfix)
  · obtain ⟨i,hi⟩ := hn
    exact ⟨i, fun h => hi (congrArg (poleField z).val h)⟩
  · intro i
    apply (poleField z).val.injective
    simp only [map_pow, map_add, map_mul, map_natCast, map_sub]
    exact hy i

#print axioms poleDegree
end
end Buchi.S3.Param
