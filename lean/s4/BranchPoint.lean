import BranchCubic
open AlgebraicFunctionFields.V Module
noncomputable section
namespace Buchi.S4

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F]

/-- A degree one space on the genus one curve. -/
theorem rrLine (hg : genusImpl k F = 1) {D : Dv k F} (hd : D.degree = 1)
    {f g : F} (hf : f ∈ pImpl D) (hg' : g ∈ pImpl D) (hn : f ≠ 0) :
    ∃ c : k, algebraMap k F c * f = g := by
  have hr := genusOneDimension D hg (by omega)
  have h1 : finrank k (pImpl D) = 1 := by change canonicalHeights_2 D = 1; omega
  have nz : (⟨f,hf⟩ : pImpl D) ≠ 0 := fun h => hn (congrArg Subtype.val h)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨f,hf⟩ : pImpl D) nz).mp h1 ⟨g,hg'⟩
  exact ⟨c,(Algebra.smul_def c f).symm.trans (congrArg Subtype.val hc)⟩

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem poleMem {q P : valuationSubringInProof k F} (hne : P ≠ q)
    {f : F} (hf : f ≠ 0) {n r : ℤ} (hp : -n ≤ q.valuationIdentity f)
    (hz : r ≤ P.valuationIdentity f)
    (ho : ∀ R : valuationSubringInProof k F, R ≠ q → 0 ≤ R.valuationIdentity f) :
    f ∈ pImpl (Finsupp.single q n - Finsupp.single P r) := by
  rw [valuationIdentityIff_3 hf]
  intro R
  by_cases h : R = q
  · subst R; simpa [Ne.symm hne] using hp
  by_cases h' : R = P
  · subst R; simpa [hne] using hz
  simpa [h,h'] using ho R h

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem regularShift (P : valuationSubringInProof k F) {x : F}
    (hx : 0 ≤ P.valuationIdentity x) (c : k) :
    0 ≤ P.valuationIdentity (x - algebraMap k F c) :=
  (P.vAddIffValuation _).mpr (P.1.map_sub_le ((P.vAddIffValuation _).mp hx)
    ((P.vAddIffValuation _).mp (P.algebraMapEqZero c).ge))

namespace Mark
variable (M : Mark k F)

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem yPole : M.q.valuationIdentity M.y = -3 := by
  have h := congrArg M.q.valuationIdentity M.cubic
  have hp : M.q.valuationIdentity M.x < 0 := by rw [M.pole]; decide
  rw [pow_two, M.q.orderIdentity_2 M.y_ne M.y_ne,
    M.q.orderIdentity_2 (mul_ne_zero M.x_ne (M.shift_ne _)) (M.shift_ne _),
    M.q.orderIdentity_2 M.x_ne (M.shift_ne _), shiftPole _ hp, shiftPole _ hp, M.pole] at h
  omega

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem yShift_ne (c : k) : M.y - algebraMap k F c ≠ 0 := by
  have h := M.yPole
  intro he
  rw [sub_eq_zero.mp he, M.q.algebraMapEqZero] at h
  omega

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem yRegular (P : valuationSubringInProof k F) (hP : P ≠ M.q) :
    0 ≤ P.valuationIdentity M.y := by
  have h := congrArg P.valuationIdentity M.cubic
  rw [pow_two, P.orderIdentity_2 M.y_ne M.y_ne,
    P.orderIdentity_2 (mul_ne_zero M.x_ne (M.shift_ne _)) (M.shift_ne _),
    P.orderIdentity_2 M.x_ne (M.shift_ne _)] at h
  have hx := M.regular P hP
  have h₁ := regularShift P hx M.a
  have h₂ := regularShift P hx M.b
  omega

/-- Both coordinates cannot be stationary at the same finite place:
they would give two independent elements in L(3q−2P). -/
theorem notBoth (hg : genusImpl k F = 1) (P : valuationSubringInProof k F) (hne : P ≠ M.q)
    {c d : k} (hx : 2 ≤ P.valuationIdentity (M.x - algebraMap k F c))
    (hy : 2 ≤ P.valuationIdentity (M.y - algebraMap k F d)) : False := by
  have hxp := (shiftPole M.q (show M.q.valuationIdentity M.x < 0 by rw [M.pole]; decide) c).trans M.pole
  have hyp := (shiftPole M.q (show M.q.valuationIdentity M.y < 0 by rw [M.yPole]; decide) d).trans M.yPole
  have hd : (Finsupp.single M.q (3:ℤ) - Finsupp.single P 2).degree = 1 := by
    rw [map_sub, Finsupp.degree_single, Finsupp.degree_single]; decide
  obtain ⟨z,hz⟩ := rrLine hg hd
    (poleMem hne (M.shift_ne c) (by omega) hx (fun R h => regularShift R (M.regular R h) c))
    (poleMem hne (M.yShift_ne d) (by omega) hy (fun R h => regularShift R (M.yRegular R h) d))
    (M.shift_ne c)
  have hn : algebraMap k F z ≠ 0 := left_ne_zero_of_mul (hz ▸ M.yShift_ne d)
  have h := congrArg M.q.valuationIdentity hz
  rw [M.q.orderIdentity_2 hn (M.shift_ne c), M.q.algebraMapEqZero, hxp, hyp] at h
  omega

end Mark
#print axioms Mark.notBoth
end Buchi.S4
