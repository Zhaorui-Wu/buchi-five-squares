import SamplingIdeal
open AlgebraicFunctionFields.V Module IntermediateField MvPolynomial
noncomputable section
namespace Buchi.S4

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F]

/-- The canonical choice of pole budget contains both coordinates. -/
theorem pairPoles {x y : F} (hx : Transcendental k x)
    (hy : y ∈ pImpl (natDegreeBound k x)⁻) :
    ∀ i, (![x,y] : Fin 2 → F) i ∈ pImpl (natDegreeBound k x)⁻ := by
  intro i
  fin_cases i
  · change x ∈ pImpl _
    exact withZeroIff.mpr (fun P => by
      rw [subtypeIdentity_3 (show x ≠ 0 from fun e => hx (e ▸ isAlgebraic_zero)) P]
      exact le_max_right _ _)
  · exact hy

/-- Obtain genuine places, indexed by the integers 0,...,m−1,
without a smoothness assumption on their plane images. -/
theorem integerGrid [CharZero k] {x : F} (hx : Transcendental k x) (m : ℕ) :
    ∃ P : Fin m → valuationSubringInProof k F, Function.Injective P ∧
      ∀ i, (natDegreeBound k x)⁻ (P i) = 0 ∧ (P i).ev x = (i.val : k) := by
  choose P hP using fun i : Fin m => existsHeightOneSpectrumAsIdeal hx (i.val : k)
  have hv (i : Fin m) : (P i).ev x = (i.val : k) := (P i).optionEquivLeftEqAeval (hP i)
  refine ⟨P,?_,fun i => ⟨?_,hv i⟩⟩
  · intro i j e
    have h := hv i
    rw [e, hv j] at h
    exact Fin.ext (Nat.cast_injective (R := k) h.symm)
  · change max (-(natDegreeBound k x (P i))) 0 = 0
    rw [valuationIdentityIdentity_3]
    exact max_eq_right (neg_nonpos.mpr (((P i).vAddIffValuation _).mpr (oneBound_38 _ (hP i))))

/-- For n²+1 distinct places over the indicated integers, the only
polynomials of total degree ≤ n vanishing on the samples are the
scalar multiples of G. -/
theorem sampleLine {x y : F} (hx : Transcendental k x)
    (hy : y ∈ pImpl (natDegreeBound k x)⁻) {n : ℕ} (hn : finrank k⟮x⟯ F = n)
    {G : MvPolynomial (Fin 2) k} (hi : Irreducible G) (hr : aeval ![x,y] G = 0)
    (hd : G.totalDegree = n)
    {P : Fin (n ^ 2 + 1) → valuationSubringInProof k F} (hinj : Function.Injective P)
    (hP : ∀ i, (natDegreeBound k x)⁻ (P i) = 0 ∧ (P i).ev x = (i.val : k))
    {p : MvPolynomial (Fin 2) k} (hp : p.totalDegree ≤ n) :
    (∀ i, eval ![(i.val : k), (P i).ev y] p = 0) ↔ ∃ c : k, p = c • G := by
  classical
  let T := Finset.univ.image P
  have hreg : ∀ Q ∈ T, (natDegreeBound k x)⁻ Q = 0 := by
    intro Q hQ
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hQ
    exact (hP i).1
  have hmany : (n:ℤ) * ((natDegreeBound k x)⁻).degree < T.card := by
    rw [degreeEqFinrank hx, hn, show T.card = n ^ 2 + 1 by
      unfold T
      rw [Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin]]
    simp [pow_two]
  have hv := pairPoles hx hy
  have he := sampleZeros (negPart_nonneg _) hv hp T hreg hmany
  have hev (i : Fin (n ^ 2 + 1)) :
      (fun j => (P i).ev ((![x,y] : Fin 2 → F) j)) = ![(i.val : k), (P i).ev y] := by
    funext j
    fin_cases j
    · exact (hP i).2
    · rfl
  constructor
  · intro h
    apply smallRelation (v := ![x,y]) hx (P 0) (sampleRegular hv _ (hP 0).1)
      hi hr (hp.trans hd.ge)
    apply he.mp
    intro Q hQ
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hQ
    rw [hev]
    exact h i
  · rintro ⟨c,rfl⟩ i
    rw [← hev]
    apply he.mpr _ (P i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rw [map_smul, hr, smul_zero]

#print axioms sampleLine
#print axioms integerGrid
end Buchi.S4
