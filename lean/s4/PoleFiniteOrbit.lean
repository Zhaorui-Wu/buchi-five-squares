import PoleCharts

open Polynomial AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S3 Buchi.S4.Window Buchi.S4.Window.NF
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "LS" => LaurentSeries AA
local notation "PS" => PowerSeries AA
local notation "Gal" => (AA ≃ₐ[ℚ] AA)
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

/-- Only finitely many conjugates of the finite origin occur. Over each
    conjugate we take the roots of the monic equation for the scaled ordinate. -/
theorem PointedPlane.finite_orbit_roots (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) (ι : D →ₐ[AA] LS) (α : AA) (e : ℕ)
    (hv : ι v = HahnSeries.ofPowerSeries ℤ AA (PowerSeries.C α + PowerSeries.X^e))
    (f : PS) (hf : HahnSeries.ofPowerSeries ℤ AA f = ι ((planeA P:D)*u)) :
    ∃ U : Finset PS, ∀ σ : Gal, PowerSeries.map σ.toRingEquiv.toRingHom f ∈ U := by
  classical
  let J := HahnSeries.ofPowerSeries ℤ AA
  let t (b : AA) : LS := J (PowerSeries.C b + PowerSeries.X^e)
  let A := planeA P
  let n := P.degreeOf 0
  let q (b : AA) (i : Fin n) : LS :=
    (A:LS)^(n-i.val-1) * Polynomial.aeval (t b) (planeQ P i)
  let g (b : AA) : Polynomial LS := X^n + ∑ i : Fin n, C (q b i) * X^i.val
  have hg (b : AA) : (g b).Monic := monic_X_pow_add (degree_sum_fin_lt (q b))
  let O := ((minpoly ℚ α).aroots AA).toFinset
  refine ⟨O.biUnion (fun b => (g b).roots.toFinset.image (Function.invFun J)),?_⟩
  intro σ
  have ho : σ α ∈ O := by
    apply Multiset.mem_toFinset.mpr
    apply mem_aroots.mpr
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral α),?_⟩
    rw [Polynomial.aeval_algHom_apply σ α,minpoly.aeval,map_zero]
  let ψ := (conjugate σ).toRingHom.comp ι.toRingHom
  have hfix : ψ v = t (σ α) := by
    change conjugate σ (ι v) = _
    rw [hv,conjugate_series,map_add,PowerSeries.map_C,map_pow,PowerSeries.map_X]
    rfl
  have hψ (p : Polynomial ℤ) : ψ (Polynomial.aeval v p) = Polynomial.aeval (t (σ α)) p := by
    simp only [aeval_eq_sum_range,Algebra.smul_def,eq_intCast,map_sum,map_mul,
      map_intCast,map_pow,hfix]
  have he : J (PowerSeries.map σ.toRingEquiv.toRingHom f) = (A:LS) * ψ u := by
    rw [show J = HahnSeries.ofPowerSeries ℤ AA from rfl,← conjugate_series,hf,
      map_mul,map_intCast,map_mul,map_intCast]
    rfl
  apply Finset.mem_biUnion.mpr
  refine ⟨σ α,ho,Finset.mem_image.mpr ⟨_,?_,Function.leftInverse_invFun
    (show Function.Injective J from HahnSeries.ofPowerSeries_injective) _⟩⟩
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots (hg _).ne_zero).mpr
  rw [IsRoot.def,he]
  simp only [g,eval_add,eval_pow,eval_X,eval_finsetSum,eval_mul,eval_C]
  have hn : 0 < n := (h.power htop).2.1
  have hy := congrArg ψ (planeEquation P u v htop h.generic)
  simp only [map_add,map_mul,map_intCast,map_pow,map_sum,map_zero,hψ] at hy
  have hm := congrArg (fun r => (A:LS)^(n-1)*r) hy
  change (A:LS)^(n-1)*((A:LS)*ψ u^n +
    ∑ i : Fin n, Polynomial.aeval (t (σ α)) (planeQ P i) * ψ u^i.val) = _ at hm
  simp only [mul_add,Finset.mul_sum,mul_zero] at hm
  rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel hn] at hm
  rw [mul_pow]
  convert hm using 2
  apply Finset.sum_congr rfl
  intro i _
  unfold q
  rw [mul_pow,mul_mul_mul_comm,← pow_add,show n-i.val-1+i.val = n-1 by omega]

#print axioms PointedPlane.finite_orbit_roots
end
end Buchi.S4
