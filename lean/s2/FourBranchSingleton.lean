import FourBranchWindow

open WeierstrassCurve
namespace Buchi.S2.FourBranch
open FourContacts FourKind
noncomputable section
variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

theorem restriction_inj (f : G →+ G') (hi : Function.Injective f)
    {h : FourContacts} {m : ℤ} {D T : G} (hr : Restriction h m (f D) (f T)) :
    Restriction h m D T := by
  have hf (a b c d : Bool) : f (parity T a b c d) = parity (f T) a b c d := by
    unfold parity
    split <;> simp
  intro a b c d
  apply hi
  simp only [map_add, map_zsmul, map_neg, hf]
  exact hr a b c d

variable {K L ι : Type} [Field K] [CharZero K] [Field L] [CharZero L]
  {P : ι → FourBranch K} {e : L →+* K}

theorem rational_lifts {τ : L →+* L} {y : Fin 5 → L} (ho : Orbit P e τ y)
    (z : L) (hz : z ≠ 0) (q : Fin 5 → ℚ) (hy : ∀ i, y i = q i*z)
    (i : ι) (hi : mult P i ≠ 0) : Lift P e (fun j => (q j : L)) i := by
  rcases ho i hi with ⟨u,hu,he⟩|⟨u,hu,he⟩
  · refine ⟨u*e z,mul_ne_zero hu (by simpa),fun j => ?_⟩
    rw [he,hy,map_mul]
    ring
  · refine ⟨u*e (τ z),mul_ne_zero hu (by simpa),fun j => ?_⟩
    rw [he,Function.comp_apply,hy,map_mul,map_ratCast,map_mul]
    ring

variable [Fintype ι] [DecidableEq L]

theorem singleton_row (hp : PlanePush P e) (q : Fin 5 → ℚ) (hq : ∀ i, q i^2 = 1)
    (hl : ∀ i, mult P i ≠ 0 → Lift P e (fun j => (q j : L)) i)
    (a u v b : Fin 5) (hw : FourWindow asymmetric a u v b) :
    Restriction (four P a u v b) (degree P)
      (degree P • asymmetricProjection (q a) (q u) (q v) (q b)
        (hq a) (hq u) (hq v) (hq b)) asymmetric.signPoint := by
  have hn : q b ≠ 0 := by
    intro hz
    have h := hq b
    norm_num [hz] at h
  obtain ⟨p,hp,hr⟩ := hp asymmetric a u v b hw
    (fun i hi => (hl i hi).denom (by exact_mod_cast hn))
  let F := fourExtend L asymmetric
  let A := asymmetricProjection (q a) (q u) (q v) (q b) (hq a) (hq u) (hq v) (hq b)
  have he (i : ι) (hi : mult P i ≠ 0) : p i = F A := by
    let x := asymmetric.x (q a) (q b)
    let y : ℚ := asymmetric.ell*q a*q u*q v/(q b)^3
    have hc : asymmetric.curve.Nonsingular x y := by
      rw [← Affine.equation_iff_nonsingular,curve_eq]
      exact asymmetric.cubic _ _ _ _ 0 (by rw [hq,hq,add_zero])
        (by rw [hq,hq,mul_zero,add_zero]) (by rw [hq,hq,mul_zero,add_zero]) hn
    have hs : (asymmetric.curveOver L).Nonsingular x y :=
      (asymmetric.curve.baseChange_nonsingular (Algebra.ofId ℚ L).injective x y).mpr hc
    exact (hp i hi).point (hl i hi) (by simp [x,FourKind.x]) (by simp [y]) hs
  have hi : Function.Injective F :=
    Affine.Point.map_injective (W' := asymmetric.curve) (Algebra.ofId ℚ L)
  apply restriction_inj F hi
  rw [map_zsmul]
  have heq : ∑ i, mult P i • p i = degree P • F A := by
    rw [degree,Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hh : mult P i = 0
    · simp [hh]
    rw [he i hh]
  rw [heq] at hr
  exact hr

#print axioms singleton_row
end
end Buchi.S2.FourBranch
