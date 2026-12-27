import BranchPoint

open AlgebraicFunctionFields.V Module
open scoped WithZero
noncomputable section
namespace Buchi.S4

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F] {q : valuationSubringInProof k F}

/-- A function of exact pole order n at the marked place and regular elsewhere. -/
structure PurePole (q : valuationSubringInProof k F) (n : ℤ) (x : F) : Prop where
  mem : x ∈ pImpl (Finsupp.single q n)
  eq : q.1 x = WithZero.exp n

theorem existsPurePole (hg : genusImpl k F = 1) (q : valuationSubringInProof k F)
    (n : ℤ) (hn : 2 ≤ n) : ∃ x, PurePole q n x := by
  let D := Finsupp.single q n
  have hd : D.degree = n := Finsupp.degree_single _ _
  have hd' : (D - mvPolynomialEqAeval q).degree = n - 1 := by
    rw [map_sub, hd, Finsupp.degree_single]
  have h := genusOneDimension D hg (by omega)
  have h' := genusOneDimension (D - mvPolynomialEqAeval q) hg (by omega)
  have hne : ¬ pImpl D ≤ pImpl (D - mvPolynomialEqAeval q) := by
    intro hs
    have : canonicalHeights_2 D ≤ canonicalHeights_2 (D - mvPolynomialEqAeval q) :=
      Submodule.finrank_mono hs
    omega
  obtain ⟨x,hx,hnx⟩ := Set.not_subset.mp hne
  exact ⟨x,hx,(withZeroIdentity_2 hx hnx).trans (by rw [show D = _ from rfl, Finsupp.single_eq_same])⟩

namespace PurePole

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem mul {x y : F} {n m : ℤ} (hx : PurePole q n x) (hy : PurePole q m y) :
    PurePole q (n + m) (x*y) := by
  refine ⟨?_,by rw [map_mul, hx.eq, hy.eq, WithZero.exp_add]⟩
  rw [Finsupp.single_add]
  exact mulMemAdd_2 hx.mem hy.mem

/-- Cancel the leading pole coefficient by taking a residue. -/
theorem cancel {x y : F} {n : ℤ} (hx : PurePole q n x)
    (hy : y ∈ pImpl (Finsupp.single q n)) :
    ∃ c : k, y - algebraMap k F c * x ∈ pImpl (Finsupp.single q (n-1)) ∧
      (q.1 y = WithZero.exp n → c ≠ 0) := by
  have hp : q.1 x ≠ 0 := hx.eq.symm ▸ WithZero.exp_ne_zero
  have hn := (q.1.ne_zero_iff).mp hp
  have hu : q.1 (y / x) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (pos_of_ne_zero hp), hx.eq]
    simpa using withZeroIff.mp hy q
  let c := q.ev (y / x)
  refine ⟨c,?_,?_⟩
  · have h := (pImpl (Finsupp.single q n)).sub_mem hy
      (show algebraMap k F c * x ∈ _ by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ hx.mem)
    rw [Finsupp.single_sub]
    by_contra h'
    have h'' := withZeroIdentity_2 h h'
    rw [Finsupp.single_eq_same, ← hx.eq] at h''
    have hsmall := mul_lt_of_lt_one_left (pos_of_ne_zero hp) (q.specMapIdentity hu)
    rw [← map_mul, sub_mul, div_mul_cancel₀ _ hn, h''] at hsmall
    exact lt_irrefl _ hsmall
  · intro he hc
    have hlt := (q.valuationIff_7 hu).mp hc
    rw [map_div₀, he, ← hx.eq, div_self hp] at hlt
    exact lt_irrefl _ hlt

end PurePole

/-- The seven pole monomials give a cubic whose leading coefficient is nonzero. -/
theorem poleCubic (hg : genusImpl k F = 1) {x y : F}
    (hx : PurePole q 2 x) (hy : PurePole q 3 y) :
    ∃ a b c d e f : k, a ≠ 0 ∧
      y^2 = algebraMap k F a * x^3 + algebraMap k F b * x * y +
            algebraMap k F c * x^2 + algebraMap k F d * y + algebraMap k F e * x +
            algebraMap k F f := by
  have hx2 : PurePole q 4 (x*x) := hx.mul hx
  have hx3 : PurePole q 6 (x*x*x) := hx2.mul hx
  have hxy : PurePole q 5 (x*y) := hx.mul hy
  have hy2 : PurePole q 6 (y*y) := hy.mul hy
  obtain ⟨a,ha,ha'⟩ := hx3.cancel hy2.mem
  obtain ⟨b,hb,_⟩ := hxy.cancel ha
  obtain ⟨c,hc,_⟩ := hx2.cancel hb
  obtain ⟨d,hd,_⟩ := hy.cancel hc
  obtain ⟨e,he,_⟩ := hx.cancel hd
  have h₁ : (1:F) ∈ pImpl (mvPolynomialEqAeval q) :=
    withZeroExpLeExpLe (Finsupp.single_nonneg.2 zero_le_one) (withZeroIff.mpr (by simp))
  obtain ⟨f,hf⟩ := rrLine hg (Finsupp.degree_single q 1) h₁ he one_ne_zero
  refine ⟨a,b,c,d,e,f,ha' hy2.eq,?_⟩
  rw [mul_one] at hf
  rw [hf]
  ring

end Buchi.S4

#print axioms Buchi.S4.poleCubic
