import FourBranchSingleton

open PowerSeries
namespace Buchi.S2.FourBranch
open FourKind FourContacts
noncomputable section
variable {K L ι : Type} [Field K] [CharZero K] [Field L] [CharZero L]
  {P : ι → FourBranch K} {e : L →+* K} {y : Fin 5 → L}

theorem at_infinity {i : ι} (hi : mult P i ≠ 0) : (P i).w.constantCoeff = 0 := by
  apply order_ne_zero_iff_constCoeff_eq_zero.mp
  intro h
  simp [mult,h] at hi

theorem Lift.boundary {i : ι} (hl : Lift P e y i) (hi : mult P i ≠ 0) :
    (∃ a, y a ≠ 0) ∧
      ∀ a, y a ^ 2 = y 0 ^ 2 + a.val*(y 1 ^ 2 - y 0 ^ 2) := by
  have hw := at_infinity hi
  obtain ⟨z,hz,he⟩ := hl
  constructor
  · obtain ⟨a,ha⟩ := (P i).free.resolve_left (not_not.mpr hw)
    refine ⟨a,fun ha' => ha ?_⟩
    change residue P i a = 0
    rw [he,ha',map_zero,mul_zero]
  have hs (a : Fin 5) :
      z^2 * e (y a)^2 = (P i).u.constantCoeff + a.val*(P i).v.constantCoeff := by
    have hh := congrArg PowerSeries.constantCoeff ((P i).eqn a)
    have he' := he a
    unfold residue at he'
    simpa [he',hw,mul_pow] using hh
  have h₀ := hs 0
  have h₁ := hs 1
  norm_num at h₀ h₁
  intro a
  apply e.injective
  apply mul_left_cancel₀ (pow_ne_zero 2 hz)
  rw [map_add,map_mul,map_sub,map_natCast,map_pow,map_pow,map_pow]
  linear_combination hs a - h₀ - (a.val:K)*(h₁-h₀)

variable [Fintype ι] [DecidableEq L] {τ : L →+* L}

theorem branch_singleton (hd : 0 < degree P) (hm : Degree P (degree P))
    (ho : Orbit P e τ y) (hp : PlanePush P e) : SingletonRestrictions y := by
  intro z hz q hy hq
  have hl := rational_lifts ho z hz q hy
  refine ⟨allFive P,degree P,hd,five_nonneg P,five_pair13 P _ hm,?_⟩
  rw [merge₁,merge₃]
  exact ⟨window_pairs P _ hm (r := asymmetric) (by decide),
    window_pairs P _ hm (r := asymmetric) (by decide),
    singleton_row hp q hq hl 4 3 2 0 (by decide), singleton_row hp q hq hl 0 1 2 4 (by decide)⟩

theorem branch_exclude (hτ : Function.Involutive τ)
    (fix : ∀ z : L, τ z = z → ∃ q : ℚ, (q:L) = z)
    (hd : 0 < degree P) (hm : Degree P (degree P))
    (ho : Orbit P e τ y) (hp : PlanePush P e) : False := by
  have hex : ∃ i, mult P i ≠ 0 := by
    by_contra! hz
    simp [degree,hz] at hd
  obtain ⟨i,hi⟩ := hex
  have hg : (∃ a, y a ≠ 0) ∧
      ∀ a, y a ^ 2 = y 0 ^ 2 + a.val*(y 1 ^ 2 - y 0 ^ 2) := by
    rcases ho i hi with h|h
    · exact h.boundary hi
    obtain ⟨⟨a,ha⟩,he⟩ := h.boundary hi
    refine ⟨⟨a,fun heq => ha (by simp [heq])⟩,fun j => τ.injective ?_⟩
    simpa using he j
  exact four_coordinates_exclude τ hτ fix _ _ y hg.1 hg.2
    (fun _ => branch_singleton hd hm ho hp) (fun _ => branch_windows hτ hd hm ho hp)

#print axioms branch_exclude
end
end Buchi.S2.FourBranch
