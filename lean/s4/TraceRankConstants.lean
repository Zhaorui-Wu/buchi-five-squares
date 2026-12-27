import TraceRankPointed

open IntermediateField AlgebraicFunctionFields.V Module Polynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
variable {k F K I : Type} [Field k] [Field F] [Field K] {n m : ℕ}

theorem span_singleton_of_extend (φ : K →+* k) (x y : I → K)
    (c : k) (he : ∀ i, φ (x i) = c * φ (y i)) : x ∈ K ∙ y := by
  by_cases hy : ∀ i, y i = 0
  · have hx : x = 0 := by
      funext i
      apply φ.injective
      simp [he,hy]
    rw [hx]
    exact Submodule.zero_mem _
  obtain ⟨i,hi⟩ := not_forall.mp hy
  refine Submodule.mem_span_singleton.mpr ⟨x i / y i,?_⟩
  funext j
  apply φ.injective
  rw [Pi.smul_apply,smul_eq_mul,map_mul,map_div₀,he,he,mul_div_cancel_right₀ _
    ((_root_.map_ne_zero φ).mpr hi)]

theorem power_unique [Algebra k F] {a y : F} (ht : Transcendental k a)
    (b : Basis (Fin n) k⟮a⟯ F) (hb : ∀ i, b i = y^i.val)
    (p q : Fin n → Polynomial k)
    (he : ∑ i, aeval a (p i) * y^i.val = ∑ i, aeval a (q i) * y^i.val) :
    ∀ i, p i = q i := by
  obtain ⟨_,_,_,_,hev⟩ := algebraMapEqAeval_3 ht
  let φ := algebraMap (Polynomial k) k⟮a⟯
  have hφ (z : Polynomial k) : algebraMap k⟮a⟯ F (φ z) = aeval a z :=
    (IsScalarTower.algebraMap_apply (Polynomial k) k⟮a⟯ F z).symm.trans (hev z)
  have hs : ∑ i, φ (p i) • b i = ∑ i, φ (q i) • b i := by
    simp_rw [Algebra.smul_def,hφ,hb]
    exact he
  intro i
  apply transcendental_iff_injective.mp ht
  rw [← hφ,← hφ,Fintype.linearIndependent_iffₛ.mp b.linearIndependent _ _ hs i]

variable {E : IntermediateField ℚ AA} [Algebra E K]

def constantVector (K : Type) [Field K] [Algebra E K] (m n : ℕ) (Δ : Polynomial E) :
    Fin n × Fin (m+1) → K :=
  coeffVector K m fun i => if i.val = 0 then Δ else 0

#print axioms power_unique

/-- A single explicitly known line excludes every constant, without
assuming descent of the constant scalar or of the RR space. -/
theorem section_trans_of_out [Algebra AA F] {a y f : F}
    (ht : Transcendental AA a) (hn : 0 < n)
    (b : Basis (Fin n) AA⟮a⟯ F) (hb : ∀ i, b i = y^i.val)
    (φ : K →ₐ[E] AA) (Δ : Polynomial E) (N : Fin n → Polynomial E)
    (he : aeval a (Δ.map E.val.toRingHom) * f =
      ∑ i, aeval a ((N i).map E.val.toRingHom) * y^i.val)
    (hout : coeffVector K m N ∉ K ∙ constantVector K m n Δ) :
    Transcendental AA f := by
  apply transcendentalIffRange.mpr
  rintro ⟨c,rfl⟩
  let U (i : Fin n) : Polynomial E := if i.val = 0 then Δ else 0
  have hs : ∑ i, aeval a ((N i).map E.val.toRingHom) * y^i.val =
      ∑ i, aeval a (Polynomial.C c * (U i).map E.val.toRingHom) * y^i.val := by
    rw [← he,Finset.sum_eq_single (⟨0,hn⟩ : Fin n)]
    · simp [U,mul_comm]
    · intro j _ hj
      have hj' : j.val ≠ 0 := fun hz => hj (Fin.ext hz)
      simp [U,hj']
    · simp
  have hu := power_unique ht b hb _ _ hs
  apply hout
  apply span_singleton_of_extend φ.toRingHom _ _ c
  intro j
  change φ (algebraMap E K ((N j.1).coeff j.2.val)) =
    c * φ (algebraMap E K ((U j.1).coeff j.2.val))
  rw [φ.commutes,φ.commutes]
  have hc := congrArg (fun p : Polynomial AA => p.coeff j.2.val) (hu j.1)
  simp only [coeff_map,coeff_C_mul] at hc
  exact hc

#print axioms section_trans_of_out
end Buchi.S4.Window.NF.RR
