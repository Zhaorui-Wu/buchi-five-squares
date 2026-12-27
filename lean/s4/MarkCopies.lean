import MarkGalois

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

def copies (s : (K →ₐ[ℚ] AA) → Gal) (r : PS) (j : K →ₐ[ℚ] AA) : PS :=
  PowerSeries.map (s j).toRingEquiv.toRingHom r

theorem copies_act (s : (K →ₐ[ℚ] AA) → Gal) (hs : ∀ j (c : K), s j c = j c)
    {r : PS} (hr : ∀ n, PowerSeries.coeff n r ∈ K) (σ : Gal) (j : K →ₐ[ℚ] AA) :
    copies s r (σ.toAlgHom.comp j) = PowerSeries.map σ.toRingEquiv.toRingHom (copies s r j) := by
  ext n
  simp only [copies,PowerSeries.coeff_map]
  have hx (c : K) : s (σ.toAlgHom.comp j) c = σ (s j c) := by rw [hs,hs]; rfl
  exact hx ⟨_,hr n⟩

include h he in
theorem PhysicalChart.copies_q {J : Type} {M : J → Mark AA D} {r w : J → PS}
    (ht : ∀ j, TwoRoots e (M j) (r j) (w j))
    (σ : Gal) (τ : J → J)
    (hτ : ∀ j, r (τ j) = PowerSeries.map σ.toRingEquiv.toRingHom (r j)) :
    ∀ j j', (M (τ j)).q = (M (τ j')).q → (M j).q = (M j').q := by
  have hp (j : J) : (M (τ j)).q =
      transportPlace σ.toRingEquiv (he.conjD h σ) (he.conjD_const h σ) (M j).q := by
    apply he.markConj_q h σ
    rw [← (ht _).1,← (ht _).1,hτ,← map_pow,conjugate_series]
  intro j j' heq
  rw [hp,hp] at heq
  exact (transportPlace σ.toRingEquiv (he.conjD h σ) (he.conjD_const h σ)).injective heq

#print axioms PhysicalChart.copies_q
end
end Buchi.S4
