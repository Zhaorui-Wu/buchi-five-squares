import FourBranchImage

open WeierstrassCurve
namespace Buchi.S2.FourBranch
open FourContacts FourKind
noncomputable section
variable {K L ι : Type} [Field K] [CharZero K] [Field L] [CharZero L]
  [DecidableEq L] [Fintype ι] {P : ι → FourBranch K}

def conjugate (r : FourKind) (τ : L →+* L) :
    (r.curveOver L).Point →+ (r.curveOver L).Point :=
  Affine.Point.map (W' := r.curve) τ.toRatAlgHom

theorem branch_windows {e : L →+* K} {τ : L →+* L} {y : Fin 5 → L}
    (hτ : Function.Involutive τ) (hd : 0 < degree P) (hm : Degree P (degree P))
    (ho : Orbit P e τ y) (hp : PlanePush P e) : WindowRestrictions τ y := by
  intro r a u v b hw hb h h'
  have hn (i : ι) (hi : mult P i ≠ 0) : residue P i b ≠ 0 := by
    rcases ho i hi with hl|hl
    · exact hl.denom hb
    · exact hl.denom (fun h => hb (τ.injective (h.trans (map_zero τ).symm)))
  obtain ⟨p,hp,hr⟩ := hp r a u v b hw hn
  let A := Affine.Point.some _ _ h
  let B := Affine.Point.some _ _ h'
  have hsel (i : ι) (hi : mult P i ≠ 0) : p i = A ∨ p i = B := by
    rcases ho i hi with hl|hl
    · exact .inl ((hp i hi).point hl rfl rfl h)
    · exact .inr ((hp i hi).point hl (by simp) (by simp) h')
  have hA : conjugate r τ A = B := by rfl
  have hB : conjugate r τ B = A := by
    unfold conjugate A B
    rw [Affine.Point.map_some,Affine.Point.some.injEq]
    exact ⟨hτ _,hτ _⟩
  have hT : conjugate r τ (fourExtend L r r.signPoint) = fourExtend L r r.signPoint :=
    Affine.Point.map_baseChange (W' := r.curve) τ.toRatAlgHom r.signPoint
  refine ⟨degree P,hd,?_⟩
  exact trace_weighted (mult P) (conjugate r τ) A B _ hA hB hT p hsel
    ⟨four P a u v b,four_nonneg P a u v b,window_pairs P _ hm hw,hr⟩

#print axioms branch_windows
end
end Buchi.S2.FourBranch
