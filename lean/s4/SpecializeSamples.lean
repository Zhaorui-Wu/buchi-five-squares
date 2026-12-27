import WindowFromRadicals
import SpecializeBudget
import SpecializeResidue
open AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers

variable {F Ω : Type} [Field F] [Algebra AA F] [Field Ω] [Algebra AA Ω]
  [submoduleInProof_4 AA Ω]
  {a r : F} {l : ℝ} {t n : ℕ}

/-- Quantitative data on the base curve, before sampling or passing to any
cover. The marked abscissa is allowed to be an affine rescaling of f. -/
def MarkedNorm (a : F) (M : Mark AA F) (l : ℝ) : Prop :=
  Small M.a (24*B) ((B:ℝ)^70*l) ∧
  ∃ (f : F) (u b : AA) (m : ℕ) (p : Fin m → Polynomial AA),
    M.x = algebraMap AA F u * f + algebraMap AA F b ∧
    Small u (24*B) ((B:ℝ)^70*l) ∧ Small b (24*B) ((B:ℝ)^70*l) ∧
    m ≤ B ∧ (∀ j, (p j).natDegree ≤ B^5) ∧
    (∀ j i, i ≤ B^5 → Small ((p j).coeff i) (24*B) ((B:ℝ)^60*l)) ∧
    f^m + ∑ j : Fin m, Polynomial.aeval a (p j) * f^j.val = 0

theorem fiberRoot (φ : F →ₐ[AA] Ω) (P : valuationSubringInProof AA Ω)
    (ha : P.1 (φ a) ≤ 1) (he : P.ev (φ a) = (t:AA)) (ht : t ≤ (32*B)^2)
    (hl : 1 ≤ l) (p : Fin n → Polynomial AA) (hn : n ≤ B)
    (hk : ∀ j, (p j).natDegree ≤ B^5) (hc : Coefficients p l)
    (hr : r^n + ∑ j : Fin n, Polynomial.aeval a (p j) * r^j.val = 0) :
    P.1 (φ r) ≤ 1 ∧ ∃ d, House (P.ev (φ r)) d (2*((B:ℝ)^72*l)) := by
  obtain ⟨hreg,hfib⟩ := finiteRootEquation P ha p (mapMonicEquation φ p hr)
  rw [he] at hfib
  exact ⟨hreg,gridRoot p hn hl hk hc ht hfib⟩

theorem MarkedNorm.sample (φ : F →ₐ[AA] Ω) (P : valuationSubringInProof AA Ω)
    (ha : P.1 (φ a) ≤ 1) (he : P.ev (φ a) = (t:AA)) (ht : t ≤ (32*B)^2)
    (hl : 1 ≤ l) {M : Mark AA F} (h : MarkedNorm a M l) :
    scalarBound (P.ev (φ M.x)) ((B:ℝ)^73*l) := by
  obtain ⟨_,f,u,b,m,p,hx,hu,hb,hm,hk,hc,hr⟩ := h
  obtain ⟨hreg,_,hf⟩ := fiberRoot φ P ha he ht hl p hm hk (smallCoefficients p hm hl hc) hr
  obtain ⟨_,hu'⟩ := smallConstant hl hu
  obtain ⟨_,hb'⟩ := smallConstant hl hb
  rw [hx,map_add,map_mul,AlgHom.commutes,AlgHom.commutes,evAffine P hreg]
  exact fitScalar hl ((hu'.mul hf).add hb') (by linarith)

variable {Z J : Type} [Field Z] [Algebra AA Z] [Algebra F Z]
  [IsScalarTower AA F Z] [Algebra Z Ω] [IsScalarTower AA Z Ω]

/-- The last two arithmetic inputs of windowFromRadicals. No height or
regularity hypotheses are imposed on the samples; in particular, values
over a discriminant zero require no exception. -/
theorem sampleBounds (D : J → Mark AA F) {H : ℕ} (p : Fin n → Polynomial AA) (hn : n ≤ B)
    (hp : ∀ j, (p j).natDegree ≤ n - j.val)
    (hr : r^n + ∑ j : Fin n, Polynomial.aeval a (p j) * r^j.val = 0)
    (hc : Coefficients p (L (Real.log H))) (hm : ∀ j, MarkedNorm a (D j) (L (Real.log H))) :
    (∀ j, scalarBound (D j).a ((B:ℝ)^73 * L (Real.log H))) ∧
    ∀ (P : valuationSubringInProof AA Ω) (t : ℕ), t ≤ (32 * B)^2 →
      (natDegreeBound AA (algebraMap Z Ω (algebraMap F Z a)))⁻ P = 0 →
      P.ev (algebraMap Z Ω (algebraMap F Z a)) = (t:AA) →
      scalarBound (P.ev (algebraMap Z Ω (algebraMap F Z r))) ((B:ℝ)^73 * L (Real.log H)) ∧
      ∀ j, scalarBound (P.ev (algebraMap Z Ω (algebraMap F Z (D j).x)))
        ((B:ℝ)^73 * L (Real.log H)) := by
  have hl := lambda_one (Real.log_natCast_nonneg H)
  constructor
  · intro j
    obtain ⟨_,hj⟩ := smallConstant hl (hm j).1
    exact fitScalar hl hj (by linarith [hj.nonneg])
  intro P t ht hP he
  let φ := (IsScalarTower.toAlgHom AA Z Ω).comp (IsScalarTower.toAlgHom AA F Z)
  have ha : P.1 (φ a) ≤ 1 := by
    change (natDegreeBound AA (φ a))⁻ P = 0 at hP
    rw [negPart_def,Finsupp.sup_apply,Finsupp.neg_apply,Finsupp.zero_apply,
      valuationIdentityIdentity_3] at hP
    apply (P.vAddIffValuation _).mp
    omega
  have hk (j) : (p j).natDegree ≤ B^5 := (hp j).trans ((Nat.sub_le _ _).trans
    (hn.trans (by decide +kernel : B ≤ B^5)))
  obtain ⟨_,_,hy⟩ := fiberRoot φ P ha he ht hl p hn hk hc hr
  exact ⟨fitScalar hl hy (by linarith [hy.nonneg]),
    fun j => (hm j).sample φ P ha he ht hl⟩

#print axioms sampleBounds
end Buchi.S4.Window.NF
