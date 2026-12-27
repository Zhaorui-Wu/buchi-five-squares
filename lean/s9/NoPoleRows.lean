import BoxInfinity
import Incidence
import ResidueDrop
import UnitPivot
import BoundedCoordinates
import PoleRows

namespace Buchi.S9
open IsLocalRing
noncomputable section
variable {L K ι J : Type} [Field L] [Field K] [Fintype ι] [Fintype J]

/-- No common root after deformation by an independent matrix.
    The translation can be any triangular shift with integral coefficients
    whose tails have strictly smaller weight than their leading variables. -/
theorem no_pole_rows (V : ValuationSubring K)
    [Algebra L V] [Algebra L K] [IsScalarTower L V K]
    (u : V) (hμ : u ∈ maximalIdeal V)
    (A : Option ι × J → V) (hA : AlgebraicIndependent L (residue V ∘ A))
    (U : J → MvPolynomial ι L) (hu : Ideal.span (Set.range U) = ⊤)
    (a w : ι → ℕ) (D : ℕ) (ha : ∀ i, 0 < a i) (hd : ∀ i, a i * w i = D)
    (x y : ι → K)
    (T : ι → Finset (ι → ℕ)) (c : ι → (ι → ℕ) → K)
    (hc : ∀ i, ∀ b ∈ T i, c i b ∈ V)
    (hw : ∀ i, ∀ b ∈ T i, W w b < w i)
    (hy : ∀ i, y i = x i + ∑ b ∈ T i, c i b * ∏ j, x j ^ b j)
    (h : PoleRows A (fun j => MvPolynomial.aeval y (U j)) u x a) : False := by
  classical
  by_cases hx : ∀ i, x i ∈ V
  · have hv : ∀ i, y i ∈ V := by
      intro i
      rw [hy]
      apply add_mem (hx i)
      exact sum_mem fun b hb => mul_mem (hc i b hb)
        (prod_mem fun j _ => pow_mem (hx j) (b j))
    obtain ⟨b,hb,⟨l,hl⟩,F,hF,hbF⟩ := bounded_coordinates V U hu y hv
    exact incidence_bounded (b := residue V ∘ b) (l := l) hA F hF hbF hl (h.bounded hμ hx b hb)
  push Not at hx
  have hn : (Finset.univ : Finset ι).Nonempty := ⟨hx.choose, Finset.mem_univ _⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ
    (fun i => V.valuation (x i ^ a i)) hn
  obtain ⟨hxk,_,⟨t,ht,htμ,ht0⟩,r,s,hr,hs,hsr,_⟩ :=
    box_infinity V a w D ha hd x y k hx (fun i => hk i (Finset.mem_univ _)) T c hc hw hy
  obtain ⟨d,b,_,⟨l,hl⟩,hb,_,hbD⟩ := unit_pivot V U hu y
  obtain ⟨hz,hrw⟩ := h.unbounded k hxk r hr b d hb
  let E := IntermediateField.adjoin L (Set.range y)
  have hE (i) : y i ∈ E := IntermediateField.subset_adjoin L _ ⟨i,rfl⟩
  have htE : (t : K) ∈ E := by rw [ht]; exact E.inv_mem (hE k)
  let v : J ⊕ ι → V := Sum.elim b s
  have hvE : ∀ j, (v j : K) ∈ E := by
    rintro (j | i)
    · exact hbD j
    · change (s i : K) ∈ E
      rw [hs]
      exact E.div_mem (pow_mem (hE i) (a i)) (pow_mem (hE k) (a k))
  let F := IntermediateField.adjoin L (Set.range (residue V ∘ v))
  have hF := residueDrop L V E (tuple_trdeg L y) v hvE t ht0 htμ htE
  apply incidence_unbounded (b := residue V ∘ b) (l := l) hA F hF
    (fun j => IntermediateField.subset_adjoin L _ ⟨Sum.inl j,rfl⟩)
    (by simp [hl]) (residue V ∘ s)
    (fun i => IntermediateField.subset_adjoin L _ ⟨Sum.inr i,rfl⟩) k hz
  intro i _
  simp only [Function.comp_apply, hsr]
  exact hrw i

#print axioms no_pole_rows
end
end Buchi.S9
