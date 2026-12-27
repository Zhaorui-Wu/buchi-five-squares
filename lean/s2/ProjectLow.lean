import ProjectField
import ProjectAbsolute
import ProjectMordell
import ProjectChoiceLaurent

open MvPolynomial Buchi.S4.Window Buchi.S5 Buchi.S11.Source06 IntermediateField
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S2
open ProjectChoice
noncomputable section
local notation "Plane" => MvPolynomial (Fin 2) ℤ

def geometric (F : Plane) := map (algebraMap ℚ AlgebraicNumbers) (map (algebraMap ℤ ℚ) F)

/-- This is a universal genus bound on models satisfying the actual MIT
definition. It does not assert existence of a normalization or a genus. -/
def LowGenus (F : Plane) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (x y : Ω) (g : ℕ),
    Transcendental AlgebraicNumbers x → AlgebraicNumbers⟮x,y⟯ = ⊤ →
    aeval ![x,y] (geometric F) = 0 → Genus Ω g → g ≤ 1

variable {E : Type} [Field E] [CharZero E] {a : Fin 5 → E} {H : ℕ} {Y : Roots}

structure LowPlane (a : Fin 5 → E) (Y : Roots) (H : ℕ) (i : Fin 5) (t : ℕ)
    (F : Plane) : Prop extends Projected a Y H i t F where
  smooth : eval ![(Y i:ℤ),Z t (fun j => (Y j:ℤ))] (pderiv 0 F) ≠ 0
  absolute : Irreducible (geometric F)
  genus : LowGenus F

omit [CharZero E] in
theorem Projected.toLow {i : Fin 5} {t : ℕ} {F : Plane}
    (p : Projected a Y H i t F) (hh : tower 216 ≤ H)
    (mit : MordellPlaneCurves.Statement) : LowPlane a Y H i t F := by
  have ha := p.absolute hh AlgebraicNumbers
  refine ⟨p,(p.regular hh).2,ha,?_⟩
  intro Ω _ _ x y g hx hgen he hG
  exact Nat.le_of_not_gt fun h => p.low hh mit
    ⟨ha,Ω,inferInstance,inferInstance,x,y,g,hx,hgen,he,h,hG⟩

/-- Select a primitive projection and a smooth low-genus equation jointly.
No boundary data are needed for this first version. -/
theorem CurveData.primitive (c : CurveData a Y H) (hh : tower 216 ≤ H)
    (mit : MordellPlaneCurves.Statement) (i : Fin 5) (hi : i = 0 ∨ i = 1)
    (hx : Transcendental ℤ (a i)) :
    let K := ℚ⟮a i⟯
    ∃ (t : ℕ) (F : Plane), 1 ≤ t ∧ t ≤ U (16*M) ∧
      K⟮Z t (restrictCoords K a)⟯ = ⊤ ∧ LowPlane a Y H i t F := by
  let K := ℚ⟮a i⟯
  obtain ⟨hfin,hd⟩ := c.degree i hi hx
  obtain ⟨t,ht,hu,hg,_,_⟩ := ProjectChoice.choose (restrictCoords K a) (restrictCoords_gen K a)
    (fun _ : Empty => (0 : Fin 5 → ℚ)) (fun p => p.elim) i hd
    (by simp) (le_refl (8*(16*M)))
  obtain ⟨F,hF⟩ := c.planes i hi t ht hu
  exact ⟨t,F,ht,hu,hg,hF.toLow hh mit⟩

#print axioms CurveData.primitive
end
end Buchi.S2
