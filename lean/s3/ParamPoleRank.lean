import ParamPoleRows
import TraceRankPointed

open Buchi.S3 IntermediateField AlgebraicFunctionFields.V Module
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open Buchi.S4.Window Buchi.S4.Window.NF Buchi.S4.Window.NF.RR
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D} {l : ℝ} {m : ℕ}
  {E : IntermediateField ℚ AA}
  {K I : Type} [Field K] [Algebra E K] [Fintype I]
  {q : valuationSubringInProof AA D}
open scoped Classical

open Polynomial
namespace Window.NF.RR
section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F] {a y f : F} {n : ℕ}

theorem poleNumerator (p : Fin n → Polynomial k) (b : Basis (Fin n) k⟮a⟯ F)
    (hb : ∀ i, b i = y^i.val) (h : y^n + ∑ i : Fin n, aeval a (p i) * y^i.val = 0)
    (hp : ∀ i, (p i).natDegree ≤ n-i.val)
    (ht : Transcendental k a)
    (hf : f ∈ pImpl (natDegreeBound k a)⁻) :
    ∃ N : Fin n → Polynomial k, (∀ i, (N i).natDegree ≤ n*(2*n+1)) ∧
      aeval a (planeGram p).det * f = ∑ i, aeval a (N i) * y^i.val := by
  have : FiniteDimensional k⟮a⟯ F := Module.Finite.of_basis b
  have hf₁ : IntegralAt k a f := by
    intro _ hev
    apply integral_of_regular hev ht
    intro P hp
    have := poleOrderIff.mp hf P
    omega
  have hf₂ : IntegralAt k a⁻¹ (a⁻¹ ^ 1 * f) := by
    intro _ hev
    apply integral_of_regular hev (invTranscendental ht)
    intro P hp
    by_cases hz : f = 0
    · rw [hz,mul_zero]
      exact (P.vAddIffValuation _).mpr (by simp)
    have hi : P.valuationIdentity a⁻¹ = -P.valuationIdentity a := by
      rw [← zpow_neg_one,P.valuationIdentityIdentity,neg_one_mul]
    rw [pow_one,P.orderIdentity_2 (inv_ne_zero ht.ne_zero) hz]
    have := poleOrderIff.mp hf P
    omega
  have hy := integralAt_plane p h
  have hy₂ := integralAt_reverse p ht.ne_zero hp h
  have htr (i : Fin n) : ∃ t : Polynomial k, t.natDegree ≤ 1+i.val ∧
      aeval a t = traceValue k⟮a⟯ (f * b i) := by
    rw [hb]
    apply traceBound ht (hf₁.mul (hy.pow i.val))
    rw [pow_add,mul_mul_mul_comm,← mul_pow]
    exact hf₂.mul (hy₂.pow _)
  choose t hdeg he using htr
  obtain ⟨_,_,_,_,hev⟩ := algebraMapEqAeval_3 ht
  let φ := algebraMap (Polynomial k) k⟮a⟯
  have hφ (z : Polynomial k) : algebraMap k⟮a⟯ F (φ z) = aeval a z :=
    (IsScalarTower.algebraMap_apply (Polynomial k) k⟮a⟯ F z).symm.trans (hev z)
  have ha := planeAction p φ y b hb (by simp_rw [hφ]; exact h)
  have hg := gramAction p φ y b hb ha
  refine ⟨_,cramerDegree p t hp hdeg,?_⟩
  have hc := traceCramer φ (planeGram p) b t f hg
    (fun i => (algebraMap k⟮a⟯ F).injective ((hφ (t i)).trans (he i)))
  simpa only [hφ,hb] using hc


theorem poles_lower (A : Matrix I (Fin n × Fin (m+1)) K) (φ : K →+* k)
    (a y δ : F) (hδ : δ ≠ 0) (hq : ((natDegreeBound k a)⁻).degree = (n:ℤ))
    (hg : genusImpl k F = 0)
    (hrep : ∀ f ∈ pImpl (natDegreeBound k a)⁻, ∃ N : Fin n → Polynomial k,
      (∀ i, (N i).natDegree ≤ m) ∧ δ*f = ∑ i, aeval a (N i) * y^i.val ∧
      (A.map φ).mulVec (vectorOf m N) = 0) : n+1 ≤ finrank K (solutions A) := by
  let V := solutions (A.map φ)
  let L := (sectionMap k n m a y δ).comp V.subtype
  let D := (natDegreeBound k a)⁻
  have hin : pImpl D ≤ LinearMap.range L := by
    intro f hf
    obtain ⟨N,hN,he,hk⟩ := hrep f hf
    refine ⟨⟨vectorOf m N,hk⟩,?_⟩
    change sectionMap k n m a y δ (vectorOf m N) = f
    rw [sectionMap_apply _ _ _ _ hN,← he,mul_div_cancel_left₀ _ hδ]
  have hrr := degreeLeGenus D
  change D.degree = (n:ℤ) at hq
  have hl : canonicalHeights_2 D ≤ finrank K (solutions A) :=
    (Submodule.finrank_mono hin).trans
      ((LinearMap.finrank_range_le L).trans (solutions_baseChange A φ))
  omega


end
section
variable {a y f : D} {n : ℕ}
  {Δ : Polynomial E} {φ : K →ₐ[E] AA} {b : Row K}
theorem pole_dvd (hb : b.RealizedAt φ a y q (poleAllowance a q) m n Δ q)
    (hd : Δ.natDegree ≤ m+n) (ha : a ≠ 0)
    (hf : f ∈ pImpl (natDegreeBound AA a)⁻) (N : Fin n → Polynomial AA)
    (hN : ∀ i, (N i).natDegree ≤ m)
    (he : aeval a (Δ.map E.val.toRingHom) * f = ∑ i, aeval a (N i) * y^i.val) :
    PowerSeries.X ^ b.order ∣ (b.extend φ.toRingHom).jetEval m N := by
  obtain ⟨ι,hv,hx,hy,ho⟩ := hb
  rw [if_pos rfl] at ho
  have hg := (b.extend φ.toRingHom).jetEval_germ N hN ι hx hy he
  have hs : -(poleAllowance a q:ℤ) ≤ (ι f).order := by
    by_cases hz : f = 0
    · simp [hz]
    rw [hv f hz]
    have := poleOrderIff.mp hf q
    unfold poleAllowance
    omega
  rw [ho,Row.threshold]
  cases h : b.origin with
  | none =>
    have hscale : (b.extend φ.toRingHom).scale = PowerSeries.X^b.e := by
      simp [Row.extend,Row.scale,h]
    rw [hscale] at hg hx
    simp only [Row.extend,Row.abscissa,h,Option.map_none,Option.elim_none,map_one] at hx
    rw [Option.elim_none,← natDegree_map_eq_of_injective E.val.toRingHom.injective]
    exact infinity_dvd (a := a) (f := f) (e := b.e) (Δ.map E.val.toRingHom)
      (natDegree_map_le.trans hd) ι hx.symm hs hg
  | some α =>
    have hscale : (b.extend φ.toRingHom).scale = 1 := by simp [Row.extend,Row.scale,h]
    rw [hscale,map_one,one_pow,one_mul] at hg
    simp only [Row.extend,Row.abscissa,Row.scale,h,Option.map_some,Option.elim_some,
      map_one,one_mul] at hx
    have hp : 0 ≤ q.valuationIdentity a := by
      rw [← hv a ha,← hx]
      exact order_nonneg_series _
    have hp' : poleAllowance a q = 0 := by unfold poleAllowance; omega
    simp only [hp',Nat.cast_zero,neg_zero] at hs
    have hφ : φ.toRingHom.comp (algebraMap E K) = E.val.toRingHom :=
      RingHom.ext fun c => φ.commutes c
    apply finite_dvd (a := a) (f := f) (e := b.e)
      φ.toRingHom (Δ.map (algebraMap E K)) α ι hx.symm hs
    rw [Polynomial.map_map,hφ]
    exact hg


end
end Window.NF.RR
theorem PointedPlane.poles_rank (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hg : genusImpl AA D = 0)
    (b : I → Row K) (φ : K →ₐ[E] AA)
    (hb : CompleteRows P u v φ b) :
    P.degreeOf 0 + 1 ≤ finrank K (solutions (system (P.degreeOf 0) (4*B^2+8) (below b))) := by
  let m := 4*B^2+8
  obtain ⟨_,hn,_,w,hw⟩ := h.power htop
  have : FiniteDimensional AA⟮v⟯ D := Module.Finite.of_basis w
  obtain ⟨_,_,_,_,hev⟩ := algebraMapEqAeval_3 h.trans_v
  have hy := planeEquation P u v htop h.generic
  have hp := scaledDegrees (A := planeA P) (planeQ P) (planeQ_degree P htop)
  have hδ := gramEvalNe (E := E) (planeQ P) hn w hw hev hy
  let Δ := (planeGram (scaledOver E (planeA P) (planeQ P))).det
  have hΔ : Δ.map E.val.toRingHom = (planeGram (scaledPlane (planeA P) (planeQ P))).det :=
    (map_gram_det (mapRingHom E.val.toRingHom) (scaledOver E (planeA P) (planeQ P))).trans
      (congrArg (fun p => (planeGram p).det) (funext (scaledOver_map E (planeQ P))))
  have hn' := htop.trans_le hd
  have hc : P.degreeOf 0 * (2 * P.degreeOf 0 + 1) ≤ m := by
    exact (Nat.mul_le_mul hn' (Nat.add_le_add (Nat.mul_le_mul_left 2 hn') (le_refl 1))).trans
      (by decide +kernel)
  have hd' : Δ.natDegree ≤ m + P.degreeOf 0 := by
    rw [← natDegree_map_eq_of_injective E.val.toRingHom.injective,hΔ]
    exact (gramDegree _ hp hn').trans (by omega)
  apply poles_lower _ φ.toRingHom v ((planeA P:D)*u) _ hδ
    (by rw [h.pole_degree htop,htop]) hg
  intro f hf
  obtain ⟨N,hN,he⟩ := poleNumerator _ w hw (scaledRelation _ hn hy) hp h.trans_v hf
  rw [← hΔ] at he
  have hm' (i) := (hN i).trans hc
  refine ⟨N,hm',he,(below_extend_ker b φ.toRingHom N).mpr fun i => ?_⟩
  obtain ⟨q,hi⟩ := (hb.1 i).2
  exact pole_dvd hi hd' h.trans_v.ne_zero hf N hm' he


#print axioms PointedPlane.poles_rank
end
end Buchi.S4
