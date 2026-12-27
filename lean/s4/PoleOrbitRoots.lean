import GeometricFrame
import PhysicalOmega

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

/-- The parameter is fixed, so every coefficient conjugate of the
    ordinate is a root of one polynomial over the Laurent field. -/
private theorem pole_roots (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) (ι : D →ₐ[AA] LS)
    (hv : ∀ σ : Gal, conjugate σ (ι v) = ι v) :
    ∃ S : Finset LS, S.card ≤ P.totalDegree ∧ ∀ σ : Gal, conjugate σ (ι u) ∈ S := by
  classical
  let q := fun i : Fin (P.degreeOf 0) => Polynomial.aeval (ι v) (planeQ P i)
  let g : Polynomial LS := C (planeA P : LS)*X^(P.degreeOf 0) +
    ∑ i : Fin (P.degreeOf 0), C (q i) * X^i.val
  have ha : (planeA P : LS) ≠ 0 := by
    rw [← map_intCast (algebraMap AA LS)]
    exact (_root_.map_ne_zero _).mpr (Int.cast_ne_zero.mpr (h.power htop).1)
  have hd : g.degree = P.degreeOf 0 := by
    exact (degree_add_eq_left_of_degree_lt ((degree_sum_fin_lt q).trans_eq
      (degree_C_mul_X_pow _ ha).symm)).trans (degree_C_mul_X_pow _ ha)
  have hg : g ≠ 0 := by
    intro he
    rw [he,degree_zero] at hd
    exact WithBot.bot_ne_coe hd
  refine ⟨g.roots.toFinset,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    ((natDegree_eq_of_degree_eq_some hd).trans htop).le),?_⟩
  intro σ
  let ψ := (conjugate σ).toRingHom.comp ι.toRingHom
  have hψ (p : Polynomial ℤ) : ψ (Polynomial.aeval v p) = Polynomial.aeval (ι v) p := by
    have hfix : ψ v = ι v := hv σ
    simp only [aeval_eq_sum_range,Algebra.smul_def,eq_intCast,map_sum,map_mul,
      map_intCast,map_pow,hfix]
  have hy := congrArg ψ (planeEquation P u v htop h.generic)
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots hg).mpr
  change g.eval (ψ u) = 0
  simpa only [g,q,eval_add,eval_mul,eval_C,eval_intCast,eval_pow,eval_X,eval_finsetSum,
    map_add,map_mul,map_intCast,map_pow,map_sum,map_zero,hψ] using hy

/-- A uniform finite orbit for the pole series, including when the chosen
    ordinate has lower pole order than the parameter. -/
theorem PointedPlane.pole_orbit_roots (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) (hp : P.totalDegree ≤ B)
    (ι : D →ₐ[AA] LS) (e : ℕ)
    (hv : 1 = HahnSeries.ofPowerSeries ℤ AA (PowerSeries.X^e) * ι v)
    (f : PS) (hf : HahnSeries.ofPowerSeries ℤ AA f =
      HahnSeries.ofPowerSeries ℤ AA (PowerSeries.X^e) * ι ((planeA P:D)*u)) :
    ∃ U : Finset PS, U.card ≤ B ∧ ∀ σ : Gal, PowerSeries.map σ.toRingEquiv.toRingHom f ∈ U := by
  classical
  let J := HahnSeries.ofPowerSeries ℤ AA
  let t : LS := J (PowerSeries.X^e)
  have ht (σ : Gal) : conjugate σ t = t := by
    unfold t J
    rw [conjugate_series,map_pow,PowerSeries.map_X]
  have hn : t ≠ 0 := left_ne_zero_of_mul (hv.symm.trans_ne one_ne_zero)
  have hfix (σ : Gal) : conjugate σ (ι v) = ι v := by
    apply mul_left_cancel₀ hn
    rw [← ht σ,← map_mul,ht σ]
    rw [show t * ι v = 1 from hv.symm,map_one]
  obtain ⟨S,hs,hr⟩ := pole_roots h htop ι hfix
  let g := fun y : LS => Function.invFun J (t * ((planeA P:LS) * y))
  refine ⟨S.image g,Finset.card_image_le.trans (hs.trans hp),fun σ => ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨_,hr σ,?_⟩
  have he := congrArg (conjugate σ) hf
  rw [conjugate_series,map_mul,ht σ,map_mul,map_intCast,map_mul,map_intCast] at he
  unfold g
  rw [← he]
  exact Function.leftInverse_invFun (show Function.Injective J from
    HahnSeries.ofPowerSeries_injective) _

#print axioms PointedPlane.pole_orbit_roots
end
end Buchi.S4
