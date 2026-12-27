import MarkPhysicalLift
import MordellReturnGerm

open AlgebraicFunctionFields.V IntermediateField MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4.Window
noncomputable section
local notation "K" => AlgebraicNumbers

theorem markParameter (z : ℤ) (c : K) :
    rationalGerm (PowerSeries.C (z:ℚ) + PowerSeries.X) ≠
      algebraMap K (LaurentSeries K) c := by
  intro he
  rw [LaurentSeries.algebraMap_apply] at he
  have hc := congrArg (fun f : LaurentSeries K => f.coeff ((1:ℕ):ℤ)) he
  change HahnSeries.coeff
      ((PowerSeries.map (algebraMap ℚ K) (PowerSeries.C (z:ℚ)+PowerSeries.X) :
        PowerSeries K) : LaurentSeries K) ((1:ℕ):ℤ) = _ at hc
  rw [LaurentSeries.coeff_coe_powerSeries,PowerSeries.coeff_map,map_add,
    PowerSeries.coeff_C] at hc
  norm_num [HahnSeries.C,HahnSeries.coeff_single] at hc

theorem markEquation (F : MvPolynomial (Fin 2) ℤ) (s t : PowerSeries ℚ)
    (hf : aeval ![s,t] F = 0) :
    aeval ![rationalGerm s,rationalGerm t] (map (algebraMap ℤ K) F) = 0 := by
  have he := congrArg rationalGerm hf
  rw [map_zero,map_aeval] at he
  rw [aeval_eq_eval₂Hom,coe_eval₂Hom,eval₂_map]
  rw [Subsingleton.elim ((algebraMap K (LaurentSeries K)).comp (algebraMap ℤ K))
    (rationalGerm.comp (algebraMap ℤ (PowerSeries ℚ)))]
  have hv : ![rationalGerm s,rationalGerm t] = fun i => rationalGerm (![s,t] i) := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  exact he

variable {R : Type} [Field R] [Algebra K R]

theorem markPhysicalGerm (F : MvPolynomial (Fin 2) ℤ)
    (hi : Irreducible (map (algebraMap ℤ K) F)) (a r : R)
    (ha : Transcendental K a) (hgen : K⟮a,r⟯ = ⊤)
    (hr : aeval ![a,r] (map (algebraMap ℤ K) F) = 0)
    (s : PowerSeries ℚ) (z : ℤ) (hs : aeval ![s,PowerSeries.C (z:ℚ)+PowerSeries.X] F = 0) :
    ∃ ι : R →+* LaurentSeries K, (∀ c : K, ι (algebraMap K R c) = HahnSeries.C c) ∧
      ι a = rationalGerm s ∧ ι r = rationalGerm (PowerSeries.C (z:ℚ)+PowerSeries.X) := by
  let t := PowerSeries.C (z:ℚ)+PowerSeries.X
  have hrange : Set.range ![a,r] = ({a,r} : Set R) := by
    ext x
    simp [eq_comm,or_comm]
  have hv : ∀ c : K, ![a,r] (0:Fin 2) ≠ algebraMap K R c :=
    fun c hc => transcendentalIffRange.mp ha ⟨c,hc.symm⟩
  have hw : ∀ c : K, ![rationalGerm s,rationalGerm t] (1:Fin 2) ≠
      algebraMap K (LaurentSeries K) c := markParameter z
  obtain ⟨ι,hι⟩ := markLift ![a,r] ![rationalGerm s,rationalGerm t]
    (by rw [hrange]; exact hgen)
    ((markKernel hv hi hr).trans (markKernel hw hi (markEquation F s t hs)).symm)
  refine ⟨ι,fun c => ?_,?_,?_⟩
  · simpa [LaurentSeries.algebraMap_apply] using hι (MvPolynomial.C c)
  · simpa using hι (X 0)
  · simpa [t] using hι (X 1)

#print axioms markPhysicalGerm
end
end Buchi.S4.Window
