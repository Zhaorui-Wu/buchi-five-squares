import FourPencilCubic
import FourCenter
import FourProjectRegular
import FourOver
import FourCovers

/-! Uniform parametrization of the pencil in the principal chart and
in its tangent direction over the center. -/
open PowerSeries
namespace Buchi.S2.FourKind
open FourBranch
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [CharZero K] {r : FourKind}
  {u v w x y : K⟦X⟧}

private theorem diagonal_coeff (R : FourBranch K) (a b c d : Mark)
    (hw : FourWindow r a.1 b.1 c.1 d.1) (hd : isDiagonal R a b c d) :
    let k := R.quad a b c d
    R.xy a c k = r.j * R.xy a b k ∧ R.xy a d k = r.last * R.xy a b k := by
  intro k
  obtain ⟨h₁,h₂⟩ := hd
  simp only [stepR,map_sub,map_natCast] at h₁ h₂
  rcases hw with ⟨hb,hc,hd⟩|⟨hb,hc,hd⟩
  · simpa [k,hb,hc,hd] using And.intro h₁ h₂
  have eb : (b.1.val:K)-a.1.val = -1 := by rw [hb,Nat.cast_add,Nat.cast_one]; ring
  have ec : (c.1.val:K)-a.1.val = -(r.j:K) := by rw [hc,Nat.cast_add]; ring
  have ed : (d.1.val:K)-a.1.val = -(r.last:K) := by rw [hd,Nat.cast_add]; ring
  simpa [k,eb,ec,ed] using And.intro h₁ h₂

omit [CharZero K] in
private theorem sign_coeff (a : Bool) (z : K⟦X⟧) :
    constantCoeff (rootSign a z) = rootSign a z.constantCoeff := by
  cases a <;> simp [rootSign]

private theorem pivot_match (a b c d : Mark) (hw : FourWindow r a.1 b.1 c.1 d.1)
    (hp : pivot a.2 b.2 c.2 d.2 u.constantCoeff v.constantCoeff w.constantCoeff)
    {A B D : K⟦X⟧} (ha : A.constantCoeff ≠ 0)
    (hb : B.constantCoeff = r.j*A.constantCoeff)
    (hd : D.constantCoeff = r.last*A.constantCoeff)
    (R : FourBranch K) (hc : R.Covers a b c d u.constantCoeff v.constantCoeff w.constantCoeff) :
    ∃ t : K, t ≠ 0 ∧ R.xy a b (R.quad a b c d) = t*A.constantCoeff ∧
      R.xy a c (R.quad a b c d) = t*B.constantCoeff ∧
      R.xy a d (R.quad a b c d) = t*D.constantCoeff := by
  have hj : 1 < r.j := by cases r <;> decide
  have hk : r.j < r.last := by cases r <;> decide
  have hn := R.chart_nonzero a b c d (by rcases hw with h|h <;> omega)
    (by rcases hw with h|h <;> omega) (by rcases hw with h|h <;> omega)
  obtain ⟨hu,hv,hw'⟩ := hp
  rcases hc with ⟨_,_,_,hi⟩|⟨t,_,he₁,he₂,he₃⟩
  · obtain ⟨h₁,h₂⟩ := diagonal_coeff R a b c d hw hi
    have h₃ : R.xy a b (R.quad a b c d) ≠ 0 := by
      intro h
      simp [h₁,h₂,h] at hn
    refine ⟨_,div_ne_zero h₃ ha,(div_mul_cancel₀ _ ha).symm,?_,?_⟩
    · rw [h₁,hb,mul_left_comm,div_mul_cancel₀ _ ha]
    · rw [h₂,hd,mul_left_comm,div_mul_cancel₀ _ ha]
  simp only [hu,hv,hw',sub_self,mul_zero] at he₁ he₂ he₃
  simp [he₁,he₂,he₃] at hn

omit [CharZero K] in
private lemma pivot_of_eq {a b c d : Bool} {U V W : K}
    (hb : rootSign b V - rootSign a U = 0)
    (hc : rootSign c W - rootSign a U = 0)
    (hd : rootSign d (1:K) - rootSign a U = 0) : pivot a b c d U V W := by
  have h := (sub_eq_zero.mp hd).symm
  exact ⟨h,(sub_eq_zero.mp hb).trans h,(sub_eq_zero.mp hc).trans h⟩

theorem Lift.pencilJet (h : Lift r u v w x y) (ht : coeff 1 x ≠ 0 ∨ coeff 1 y ≠ 0)
    (a b c d : Mark) (hw : FourWindow r a.1 b.1 c.1 d.1) :
    let k : ℕ := if pivot a.2 b.2 c.2 d.2 u.constantCoeff v.constantCoeff w.constantCoeff
      then 1 else 0
    ∃ A B D : K⟦X⟧, inPencil 0 a.2 b.2 c.2 d.2 u v w = ![X^k*A,X^k*B,X^k*D] ∧
      NonRadial A B D ∧ cubicForm a b c d A B D = 0 ∧
      ∀ R : FourBranch K, R.Covers a b c d u.constantCoeff v.constantCoeff w.constantCoeff →
        ∃ t : K, t ≠ 0 ∧ R.xy a b (R.quad a b c d) = t*A.constantCoeff ∧
          R.xy a c (R.quad a b c d) = t*B.constantCoeff ∧
          R.xy a d (R.quad a b c d) = t*D.constantCoeff := by
  intro k
  by_cases hp : pivot a.2 b.2 c.2 d.2 u.constantCoeff v.constantCoeff w.constantCoeff
  · obtain ⟨A,B,D,e₁,e₂,e₃,h₁,h₂,h₃,h₄⟩ := h.center ht a.2 b.2 c.2 d.2
      ((sign_coeff _ _).trans hp.1) ((sign_coeff _ _).trans hp.2.1)
      ((sign_coeff _ _).trans hp.2.2)
    have he : inPencil 0 a.2 b.2 c.2 d.2 u v w = ![X^k*A,X^k*B,X^k*D] := by
      simp [k,hp,inPencil,e₁,e₂,e₃]
    exact ⟨A,B,D,he,h₄,h.cubic a b c d hw k _ _ _ he,pivot_match a b c d hw hp h₁ h₂ h₃⟩
  let A := rootSign b.2 v - rootSign a.2 u
  let B := rootSign c.2 w - rootSign a.2 u
  let D := rootSign d.2 1 - rootSign a.2 u
  have he : inPencil 0 a.2 b.2 c.2 d.2 u v w = ![X^k*A,X^k*B,X^k*D] := by
    simp [k,hp,inPencil,A,B,D]
  have hn : A.constantCoeff ≠ 0 ∨ B.constantCoeff ≠ 0 ∨ D.constantCoeff ≠ 0 := by
    simp only [A,B,D,map_sub,sign_coeff,map_one]
    by_contra! h₀
    exact hp (pivot_of_eq h₀.1 h₀.2.1 h₀.2.2)
  refine ⟨A,B,D,he,h.nonRadial ht _ _ _ _ hn,h.cubic a b c d hw k _ _ _ he,?_⟩
  intro R hc
  rcases hc with ⟨hb',hc',hd',_⟩|h'
  · exact (hp (pivot_of_eq hb' hc' hd')).elim
  simpa only [A,B,D,map_sub,sign_coeff,map_one] using h'

#print axioms Lift.pencilJet
end
end Buchi.S2.FourKind
