import PrimitiveProducts
import PrimitiveValues
open Module AlgebraicFunctionFields.V IntermediateField MvPolynomial
namespace Buchi.S4
noncomputable section

variable {k X : Type} [Field k] [IsAlgClosed k] [Field X] [Algebra k X]
  [submoduleInProof_4 k X]

theorem residueSquare (P : valuationSubringInProof k X) (z : X) (hz : P.1 z ≤ 1) :
    P.ev (z ^ 2) = (P.ev z) ^ 2 := by
  rw [pow_two,pow_two]
  exact P.searchProcedureMvPolynomial hz hz

theorem residueFirst (P : valuationSubringInProof k X) {z x : X} {a : k}
    (ha : a ≠ 0) (hz : P.1 z ≤ 1) (he : z ^ 2 = algebraMap k X a * x) :
    (P.ev z) ^ 2 = a * P.ev x := by
  have hx : P.1 x ≤ 1 := by
    have h := congrArg P.1 he
    rw [map_pow,map_mul,P.2.2 a ha,one_mul] at h
    rw [← h]
    exact pow_le_one₀ zero_le hz
  rw [← residueSquare P z hz,he]
  rw [P.searchProcedureMvPolynomial (show P.1 (algebraMap k X a) ≤ 1 by rw [P.2.2 a ha]) hx]
  rw [show P.ev (algebraMap k X a) = a from P.optionEquivLeftEqAeval (by simp)]


theorem residueSecond {I : Type} [Fintype I] (P : valuationSubringInProof k X)
    (v : I → X) (a : I → k) (hv : ∀ i, P.1 (v i) ≤ 1) {z : X}
    (hz : P.1 z ≤ 1) (he : z ^ 2 = ∏ i, (v i - algebraMap k X (a i))) :
    (P.ev z) ^ 2 = ∏ i, (P.ev (v i) - a i) := by
  rw [← residueSquare P z hz,he]
  obtain ⟨φ,hφ⟩ := P.homogeneousSubmoduleEqPow
  let V : I → P.1.valuationSubring := fun i => ⟨v i,hv i⟩
  let A : I → P.1.valuationSubring := fun i => ⟨algebraMap k X (a i),
    (P.vAddIffValuation _).mp (P.algebraMapEqZero _).ge⟩
  have hA (i) : φ (A i) = a i := by
    rw [hφ]
    exact P.optionEquivLeftEqAeval (by simp [A])
  have hV (i) : φ (V i) = P.ev (v i) := hφ _
  have h := hφ (∏ i, (V i - A i))
  rw [map_prod] at h
  simp only [map_sub,hV,hA] at h
  simpa [V,A] using h.symm

variable {F E : Type} [Field F] [Algebra k F]
  [Field E] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [Algebra E X] [IsScalarTower k E X]

theorem residueSources {I J Γ : Type} [Fintype I]
    (D : J → Mark k F) (v : J → E)
    (hv : ∀ j, v j ^ 2 = algebraMap F E (D j).first)
    (d : I → J) (hd : Function.Injective (fun i => (D (d i)).q))
    {η : X} (hη : η ^ 2 = algebraMap E X (∏ j, (v (d j) - algebraMap k E (D (d j)).a)))
    (σ : Γ → X ≃+* X)
    (hσ : ∀ g, ∃ τ : J → J,
      (∀ j j', (D (τ j)).q = (D (τ j')).q → (D j).q = (D j').q) ∧
      ∀ j, σ g (algebraMap E X (v j - algebraMap k E (D j).a)) =
        algebraMap E X (v (τ j) - algebraMap k E (D (τ j)).a))
    (P : valuationSubringInProof k X) {r : F}
    (hp : ∀ j, P.1 (planeSources r v (fun g => σ g η) j) ≤ 1) :
    (∀ j, (P.ev (algebraMap E X (v j))) ^ 2 = (D j).a *
      P.ev (algebraMap E X (algebraMap F E (D j).x))) ∧
    (∀ g, ∃ e : I → J, Function.Injective e ∧
      (P.ev (σ g η)) ^ 2 = ∏ i, (P.ev (algebraMap E X (v (e i))) - (D (e i)).a)) := by
  constructor
  · intro j
    apply residueFirst P (D j).ha (hp (some (.inl j)))
    change algebraMap E X (v j) ^ 2 = _
    rw [← map_pow,hv,Mark.first,map_mul,map_mul,← IsScalarTower.algebraMap_apply k F E,
      ← IsScalarTower.algebraMap_apply k E X]
  · intro g
    obtain ⟨τ,hτ,hm⟩ := hσ g
    refine ⟨τ ∘ d,fun i i' h => hd (hτ _ _ (congrArg (fun j => (D j).q) h)),?_⟩
    apply residueSecond P (fun i => algebraMap E X (v (τ (d i))))
      (fun i => (D (τ (d i))).a) (fun i => hp (some (.inl _))) (hp (some (.inr g)))
    change (σ g η) ^ 2 = _
    rw [← map_pow,hη,map_prod,map_prod]
    simp_rw [hm,map_sub,← IsScalarTower.algebraMap_apply k E X]

#print axioms residueSources
end
end Buchi.S4
