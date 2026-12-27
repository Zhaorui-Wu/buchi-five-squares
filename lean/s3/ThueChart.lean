import ThueSmooth
import ThueIrred
import ThueKummer
import P.NumberFieldHouses.PlaneModels.Approx

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
noncomputable section
namespace Buchi.S3.Thue

variable {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E]
  {j : ℕ} {t : F} {u : E} {J : MvPolynomial (Fin 2) k} {μ : k}

private lemma genMem {A B C : Type} [Field A] [Field B] [Field C] [Algebra A B]
    {x : B} (hg : A⟮x⟯ = ⊤) (S : Subfield C) (r : B →+* C)
    (hf : ∀ a : A, r (algebraMap A B a) ∈ S) (hx : r x ∈ S) (b : B) : r b ∈ S := by
  have h : A⟮x⟯.toSubfield ≤ S.comap r := by
    rw [adjoin_toSubfield]
    apply Subfield.closure_le.mpr
    rintro y (⟨a,rfl⟩ | hy)
    · exact hf a
    · rw [Set.mem_singleton_iff.mp hy]
      exact hx
  exact h (show b ∈ A⟮x⟯.toSubfield by rw [hg]; trivial)

private lemma genTop (hg : k⟮t⟯ = ⊤) (htop : F⟮u⟯ = ⊤)
    (S : IntermediateField k E) (ht : algebraMap F E t ∈ S) (hu : u ∈ S) : S = ⊤ := by
  have hf : ∀ b : F, algebraMap F E b ∈ S.toSubfield :=
    genMem hg S.toSubfield (algebraMap F E)
      (fun a => by rw [← IsScalarTower.algebraMap_apply k F E]; exact S.algebraMap_mem a) ht
  apply top_unique
  intro z _
  exact genMem htop S.toSubfield (RingHom.id E) hf hu z

theorem chartGenerate (hg : k⟮t⟯ = ⊤) (hu : u ≠ 0) (htop : F⟮u⟯ = ⊤) :
    k⟮algebraMap F E t / u, 1/u⟯ = ⊤ := by
  let S := k⟮algebraMap F E t / u, 1/u⟯
  have hx : algebraMap F E t / u ∈ S := mem_adjoin_pair_left _ _ _
  have hy : 1/u ∈ S := mem_adjoin_pair_right _ _ _
  have hu' : u ∈ S := by simpa using S.inv_mem hy
  have ht : algebraMap F E t ∈ S := by simpa [hu] using S.mul_mem hx hu'
  exact genTop hg htop S ht hu'

theorem chartTranscendental [IsAlgClosed k] (ht : Transcendental k t) (hu : u ≠ 0)
    {f : F} (hj : 4 ≤ j) (hm : Polynomial.X^j - Polynomial.C f = minpoly F u) :
    Transcendental k (algebraMap F E t / u) := by
  rw [transcendentalIffRange]
  rintro ⟨a,ha⟩
  have ht' : t ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  have hn : algebraMap k E a ≠ 0 := ha.symm ▸ div_ne_zero ((_root_.map_ne_zero _).mpr ht') hu
  have h : u = algebraMap F E (t / algebraMap k F a) := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply k F E]
    exact (eq_div_iff hn).mpr (by rw [mul_comm, ha, div_mul_cancel₀ _ hu])
  rw [h, minpoly.eq_X_sub_C] at hm
  have he := congrArg Polynomial.natDegree hm
  rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_X_sub_C] at he
  omega

def chart (J : MvPolynomial (Fin 2) k) : Polynomial k :=
  eval₂Hom Polynomial.C ![Polynomial.X, 1] J

private theorem chartEval (t : F) (J : MvPolynomial (Fin 2) k) :
    algebraMap F E (Polynomial.aeval t (chart J)) =
      aeval ![algebraMap F E t, 1] J := by
  unfold chart
  induction J using MvPolynomial.induction_on with
  | C a => simp [← IsScalarTower.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, eval₂Hom_X', aeval_X]
    fin_cases i <;> simp

theorem chartPoint (hJ : J.IsHomogeneous j) (hμ : μ ≠ 0) (hu : u ≠ 0)
    (he : u^j = algebraMap F E
      (Polynomial.aeval t (Polynomial.C μ⁻¹ * chart J))) :
    aeval ![algebraMap F E t / u, 1/u] (J - C μ) = 0 := by
  rw [map_mul, Polynomial.aeval_C, map_mul, ← IsScalarTower.algebraMap_apply k F E,
    map_inv₀, chartEval] at he
  have h1 : aeval ![algebraMap F E t, 1] J = algebraMap k E μ * u^j := by
    rw [he, mul_inv_cancel_left₀ ((_root_.map_ne_zero _).mpr hμ)]
  have hs := eval_scale (hJ.map (algebraMap k E)) u⁻¹ ![algebraMap F E t, 1]
  rw [show (fun i => u⁻¹ * ![algebraMap F E t, 1] i) = ![algebraMap F E t / u, 1/u] by
        funext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm],
      eval_map, eval_map] at hs
  rw [map_sub, aeval_C, sub_eq_zero]
  change _ = u⁻¹^j * aeval ![algebraMap F E t, 1] J at hs
  refine hs.trans ?_
  rw [h1, inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ hu), mul_one]

#print axioms chartPoint
end Buchi.S3.Thue
