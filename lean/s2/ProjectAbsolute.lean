import ProjectRegular
import ProjectIrredQ
import ProjectUnique
import ProjectConjugate
import ProjectDescent
import ProjectDiv

open MvPolynomial Buchi.S4.Window
namespace Buchi.S2
noncomputable section


/-- The unique component at a smooth rational point descends up to a
scalar. Division descends too, so irreducibility leaves no other factor. -/
theorem smooth_absolute (K : Type) [Field K] [CharZero K] [IsAlgClosure ℚ K]
    {F : MvPolynomial (Fin 2) ℚ} {v : Fin 2 → ℚ}
    (hi : Irreducible F) (he : eval v F = 0) (hx : eval v (pderiv 0 F) ≠ 0) :
    Irreducible (map (algebraMap ℚ K) F) := by
  let f := algebraMap ℚ K
  let w : Fin 2 → K := fun i => (v i:K)
  have hn : map f F ≠ 0 := by
    intro h
    exact hi.ne_zero (map_injective f f.injective (h.trans (map_zero (map f)).symm))
  have he' : eval w (map f F) = 0 := (map_eval f v F).symm.trans (by rw [he,map_zero])
  have hx' : eval w (pderiv 0 (map f F)) ≠ 0 := by
    rw [pderiv_map]
    change eval (f ∘ v) _ ≠ 0
    rw [← map_eval]
    exact (map_ne_zero_iff f f.injective).mpr hx
  obtain ⟨G,hg,dg,eg⟩ := kernel_factor (eval w) (map f F) hn he'
  have hs : ∀ σ : K ≃ₐ[ℚ] K, Associated (map σ.toRingEquiv.toRingHom G) G := by
    intro σ
    obtain ⟨hj,dj,ej⟩ := project_conjugate (v := v) σ hg dg eg
    exact project_unique hx' hj hg dj dg ej eg
  obtain ⟨U,hu⟩ := project_descent G hg.ne_zero hs
  have hd : U ∣ F := project_div (K := K) (dvd_trans hu.dvd dg)
  have hu' : ¬ IsUnit U := fun h => hg.not_isUnit (hu.isUnit_iff.mp (h.map (map f)))
  have ha := (hi.dvd_iff.mp hd).resolve_left hu'
  exact ((associated_of_dvd_dvd (map_dvd (map f) ha.dvd) (map_dvd (map f) ha.dvd')).trans hu).symm.irreducible hg

theorem Projected.absolute {R : Type} [CommRing R] {a : Fin 5 → R} {Y : S5.Roots}
    {H t : ℕ} {i : Fin 5} {F : MvPolynomial (Fin 2) ℤ}
    (p : Projected a Y H i t F) (hh : tower 216 ≤ H) (K : Type)
    [Field K] [CharZero K] [IsAlgClosure ℚ K] :
    Irreducible (map (algebraMap ℚ K) (map (algebraMap ℤ ℚ) F)) := by
  let f := algebraMap ℤ ℚ
  let v := ![(Y i:ℤ),ProjectChoice.Z t (fun j => (Y j:ℤ))]
  refine smooth_absolute K (v := f ∘ v) (project_irred_Q p.irr p.positive) ?_ ?_
  · exact (map_eval f v F).symm.trans ((congrArg f p.actual).trans (map_zero f))
  · rw [pderiv_map,← map_eval]
    exact (map_ne_zero_iff f (by exact Int.cast_injective (α := ℚ))).mpr (p.regular hh).2

#print axioms Projected.absolute
end
end Buchi.S2
