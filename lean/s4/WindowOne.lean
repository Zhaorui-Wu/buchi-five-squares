import MarkOrbits
import WindowInside
import GermDiscrBasis

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Buchi.S3 Module
local notation "Gal" => (AA ≃ₐ[ℚ] AA)
local notation "PS" => PowerSeries AA
local notation "LS" => LaurentSeries AA
local notation "liftPS" => HahnSeries.ofPowerSeries ℤ AA
variable {e : D →ₐ[AA] LS} {K : IntermediateField ℚ AA}

omit [submoduleInProof_4 AA D] in
theorem product_equation {J I : Type} [Fintype I] (d : I → J)
    (M : J → Mark AA D) (t w : J → PS) (ht : ∀ j, TwoRoots e (M j) (t j) (w j)) :
    (liftPS (∏ i, w (d i)))^2 =
      ∏ i, ((t (d i) : LS) - algebraMap AA LS (M (d i)).a) := by
  rw [map_prod,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← map_pow,(ht _).2,map_sub,HahnSeries.ofPowerSeries_C,LaurentSeries.algebraMap_apply]

theorem conjugate_identity (E : IntermediateField ℚ AA) (f : PS) :
    conjSeries (conjLift E) f E.val = f := by
  ext n
  rw [conjSeries,conjLift_val,PowerSeries.coeff_map]; rfl

/-- One marked cubic, two roots at the physical point, and a small
discriminant. There is no assumption of a Galois family, descent,
a product cover, or even an auxiliary function field. -/
def SmallRootBasis (K : IntermediateField ℚ AA) (l : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (b : Basis I ℚ K),
    (∀ ψ : K →+* ℂ, ∀ i, ‖ψ (b i)‖ ≤ Real.exp ((B:ℝ)^82*l)) ∧
    ∀ i, IsIntegral ℤ (b i)

theorem PointedPlane.windowEither [NumberField K] {H : ℕ} (h : PointedPlane P x z u v)
    (mit : MordellPlaneCurves.Statement)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hL : 1 + coeffLogSup P ≤ L (Real.log H)) (hH : (H:ℤ) ≤ z)
    (hg : genusImpl AA D = 1) (he : PhysicalChart x z u v e)
    (m : Mark AA D) (hp : m.q.valuationIdentity v < 0)
    (hm : PlaneMark P u v (L (Real.log H)) m)
    {r w : PS} (ht : TwoRoots e m r w) (ha : m.a ∈ K)
    (hr : ∀ n, PowerSeries.coeff n r ∈ K) (hw : ∀ n, PowerSeries.coeff n w ∈ K)
    (hK : finrank ℚ K ≤ 24*B)
    (hD : Real.log |(NumberField.discr K:ℝ)| ≤ (B:ℝ)^76*L (Real.log H) ∨ SmallRootBasis K (L (Real.log H))) :
    H < tower 216 := by
  classical
  let J := K →ₐ[ℚ] AA
  let s := conjLift K
  let T := normalClosure ℚ K AA
  let M := fun j => he.markConj h m (s j)
  let : Nonempty J := ⟨K.val⟩
  obtain ⟨I,fi,d,i,hin,hlist⟩ := poleLabels M
  have htwo (j : J) : TwoRoots e (M j) (conjSeries s r j) (conjSeries s w j) :=
    ht.conj h he (s j)
  have hs := conjFamily_stable s (conjLift_apply K) d r w hr hw
  have hc := conjFamily_coeff s d r w hr hw
  have hl := (NF.planeHeight P hL).1
  have hdesc : RadicalDescent (conjFamily s d r w) (L (Real.log H)) := by
    rcases hD with hD|⟨_,_,b,hb,hi⟩
    · exact RadicalDescent.of_discriminant K _ _ hl hK hD hc hs
    · exact RadicalDescent.of_conjFamily s (conjLift_apply K) d r w hr hw _ b
        (zero_le_one.trans hl) hK hb hi
  let y := conjSeries (conjLift T) (conjProduct s d w)
  have hy : y T.val = conjProduct s d w := conjugate_identity _ _
  apply h.windowInside mit htop hd hL hH hg he M (conjSeries s r) _ d hin i y T.val _ hlist
    (fun j => he.markConj_pole h m hp (s j)) _ (fun j => PlaneMark.transport h he (s j) hm)
    hs hdesc
  · intro g
    refine ⟨conjLift T g,?_⟩
    rw [hy]
    obtain ⟨τ,hτ⟩ := copies_perm h he ht s (conjLift_apply K) hr ha (conjLift T g)
    exact ⟨τ,rfl,hτ⟩
  · intro j
    simpa only [map_pow] using (htwo j).1
  · rw [hy]
    exact product_equation d M _ _ htwo
  · rw [AlgHom.card]
    exact hK

theorem PointedPlane.windowOne [NumberField K] {H : ℕ} (h : PointedPlane P x z u v)
    (mit : MordellPlaneCurves.Statement)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hL : 1 + coeffLogSup P ≤ L (Real.log H)) (hH : (H:ℤ) ≤ z)
    (hg : genusImpl AA D = 1) (he : PhysicalChart x z u v e)
    (m : Mark AA D) (hp : m.q.valuationIdentity v < 0)
    (hm : PlaneMark P u v (L (Real.log H)) m)
    {r w : PS} (ht : TwoRoots e m r w) (ha : m.a ∈ K)
    (hr : ∀ n, PowerSeries.coeff n r ∈ K) (hw : ∀ n, PowerSeries.coeff n w ∈ K)
    (hK : finrank ℚ K ≤ 24*B)
    (hD : Real.log |(NumberField.discr K:ℝ)| ≤ (B:ℝ)^76*L (Real.log H)) :
    H < tower 216 := by
  exact h.windowEither mit htop hd hL hH hg he m hp hm ht ha hr hw hK (.inl hD)

#print axioms PointedPlane.windowEither
#print axioms PointedPlane.windowOne
end
end Buchi.S4
