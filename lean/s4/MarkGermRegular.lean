import MarkIntegralGeometry
import MordellReturnGerm

open Polynomial AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4.Window
noncomputable section

variable {k R : Type} [Field k] [Field R] [Algebra k R] [Algebra k[X] R]
  {r f : R} {s : PowerSeries k}

/-- Integrality over the polynomial projection makes the Laurent germ
    regular, by integral closedness of the formal power series DVR. -/
theorem germ_regular (ι : R →+* LaurentSeries k)
    (hι : ∀ c : k, ι (algebraMap k R c) = HahnSeries.C c)
    (hr : ι r = HahnSeries.ofPowerSeries ℤ k s)
    (hev : ∀ p, algebraMap k[X] R p = aeval r p)
    (hf : IsIntegral k[X] f) :
    ∃ w : PowerSeries k, ι f = HahnSeries.ofPowerSeries ℤ k w := by
  let φ := (aeval (R := k) s).toRingHom
  have he : (algebraMap (PowerSeries k) (LaurentSeries k)).comp φ =
      ι.comp (algebraMap k[X] R) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        hev, aeval_C, hι]
      exact HahnSeries.ofPowerSeries_C _
    · simp only [RingHom.comp_apply, φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        hev, aeval_X, hr]
      rfl
  have hi := IsIntegral.map_of_comp_eq φ ι he hf
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨w,hw.symm⟩

theorem germ_no_negative (ι : R →+* LaurentSeries k)
    (hι : ∀ c : k, ι (algebraMap k R c) = HahnSeries.C c)
    (hr : ι r = HahnSeries.ofPowerSeries ℤ k s)
    (hev : ∀ p, algebraMap k[X] R p = aeval r p)
    (hf : IsIntegral k[X] f) (i : ℤ) (hi : i < 0) :
    (ι f).coeff i = 0 := by
  obtain ⟨w,hw⟩ := germ_regular ι hι hr hev hf
  rw [hw]
  exact (PowerSeries.coeff_coe w i).trans (ite_eq_left hi)

#print axioms germ_no_negative
end
end Buchi.S4.Window

namespace Buchi.S4.Mark
noncomputable section
variable {k R : Type} [Field k] [IsAlgClosed k] [Field R] [Algebra k R]
  [submoduleInProof_4 k R] {r : R} {s : PowerSeries k} (M : Mark k R)

theorem germ_xy (ι : R →+* LaurentSeries k)
    (hι : ∀ c : k, ι (algebraMap k R c) = HahnSeries.C c)
    (hr : ι r = HahnSeries.ofPowerSeries ℤ k s)
    (hp : M.q.valuationIdentity r < 0) :
    ∃ u v : PowerSeries k, ι M.x = HahnSeries.ofPowerSeries ℤ k u ∧
      ι M.y = HahnSeries.ofPowerSeries ℤ k v := by
  let _ : Algebra k[X] R := (aeval (R := k) r).toRingHom.toAlgebra
  have hev : ∀ p, algebraMap k[X] R p = aeval r p := fun _ => rfl
  obtain ⟨u,hu⟩ := Window.germ_regular ι hι hr hev (M.x_integral hev hp)
  obtain ⟨v,hv⟩ := Window.germ_regular ι hι hr hev (M.y_integral hev hp)
  exact ⟨u,v,hu,hv⟩

theorem germ_affine (ι : R →+* LaurentSeries k)
    (hι : ∀ c : k, ι (algebraMap k R c) = HahnSeries.C c)
    (hr : ι r = HahnSeries.ofPowerSeries ℤ k s)
    (hp : M.q.valuationIdentity r < 0)
    {f : R} {a b : k} (hx : M.x = algebraMap k R a * f + algebraMap k R b) :
    ∃ u : PowerSeries k, ι f = HahnSeries.ofPowerSeries ℤ k u := by
  let _ : Algebra k[X] R := (aeval (R := k) r).toRingHom.toAlgebra
  have hev : ∀ p, algebraMap k[X] R p = aeval r p := fun _ => rfl
  exact Window.germ_regular ι hι hr hev (M.affine_integral hev hp hx)

theorem germ_first (ι : R →+* LaurentSeries k)
    (hι : ∀ c : k, ι (algebraMap k R c) = HahnSeries.C c)
    (hr : ι r = HahnSeries.ofPowerSeries ℤ k s)
    (hp : M.q.valuationIdentity r < 0) :
    ∃ u : PowerSeries k, ι M.first = HahnSeries.ofPowerSeries ℤ k u := by
  obtain ⟨u,_,hu,_⟩ := M.germ_xy ι hι hr hp
  exact ⟨PowerSeries.C M.a*u,by rw [first,map_mul,hι,hu,map_mul,HahnSeries.ofPowerSeries_C]⟩

local notation "AA" => AlgebraicNumbers
theorem rational_germ_xy {F : Type} [Field F] [Algebra AA F]
    [submoduleInProof_4 AA F] (D : Mark AA F)
    (ι : F →+* LaurentSeries AA)
    (hι : ∀ c : AA, ι (algebraMap AA F c) = HahnSeries.C c)
    {a : F} {t : PowerSeries ℚ} (ha : ι a = Window.rationalGerm t)
    (hp : D.q.valuationIdentity a < 0) :
    ∃ u v : PowerSeries AA, ι D.x = HahnSeries.ofPowerSeries ℤ AA u ∧
      ι D.y = HahnSeries.ofPowerSeries ℤ AA v :=
  D.germ_xy ι hι (s := PowerSeries.map (algebraMap ℚ AA) t) ha hp

#print axioms rational_germ_xy
end
end Buchi.S4.Mark
