import ParamTableQ
import ParamTableMass
import ParamColumnEval
import ParamRecoverDegree
import ParamRecoverKernel
import ParamRecoverCoordinate
import ParamRecoverRelation

/-! Recover one plane coordinate from a low-height parameter. The initial
rational presentation is used only to certify that the table has a kernel. -/
namespace Buchi.S3.Param

open Matrix MvPolynomial IntermediateField Module AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S4 Buchi.S4.Window Buchi.S4.Window.NF Buchi.S2

local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  [Algebra ℚ D] [IsScalarTower ℚ AA D] {P : Plane} {x z : ℤ} {u v : D} {l : ℝ}

theorem recovered (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree) (hp : P.totalDegree ≤ B)
    (hL : 1 + coeffLogSup P ≤ l) (R S : Plane)
    (hR : R.totalDegree ≤ B^3) (hS : S.totalDegree ≤ B^3)
    (mR : coeffMass R ≤ Real.exp ((B:ℝ)^31*l)) (mS : coeffMass S ≤ Real.exp ((B:ℝ)^31*l))
    (hSne : aeval ![u,v] S ≠ 0) (k : Fin 2) :
    let t := aeval ![u,v] R / aeval ![u,v] S
    let b := ![u,v] k
    Transcendental AA t → AA⟮t⟯ = ⊤ → b ∈ ℚ⟮t⟯ →
      Transcendental AA b → finrank AA⟮b⟯ D ≤ B → IntegralCoordinate l t b := by
  intro t b htr htop hbt hb hd
  have hl := (planeHeight P hL).1
  let F : Bool × Fin (B+1) → Plane := recoverColumn R S k
  have hF (i : Bool × Fin (B+1)) :=
    recoverColumn_bound R S (by decide : 2 ≤ B) le_rfl hR hS mR mS k i
  have hdeg (i) : (F i).totalDegree ≤ B^5 := (hF i).1
  have hm (i) : coeffMass (F i) ≤ Real.exp (2*(B:ℝ)^32*l) := by
    refine (hF i).2.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by norm_num))
      (zero_le_one.trans hl)
  let A := relTable P (B^5) F
  have hA : ∀ j i, |(A j i:ℝ)| ≤ Real.exp ((B:ℝ)^33*l) :=
    relTable_mass (e := 32) h ht hp hL F hdeg le_rfl (by decide) hm
  have hiff (c : Bool × Fin (B+1) → ℚ) :
      A.map (Int.castRingHom ℚ) *ᵥ c = 0 ↔
        ∑ i, c i • ((if i.1 then b else 1) * t^i.2.val) = 0 :=
    (relTable_iff h ht F hdeg c).trans (recoverColumn_eval_iff R S ![u,v] k c hSne)
  obtain ⟨p,q,dp,dq,hq,he⟩ := recoverDegree htr htop hbt hb hd
  obtain ⟨c,hc,hz⟩ := recoverRelation dp dq hq he
  obtain ⟨w,hw,hwz,hwc⟩ := recoverKernel A hl hA ⟨c,hc,(hiff c).mpr hz⟩
  exact recoverCoordinate htr w hw hwc ((hiff _).mp hwz)

#print axioms recovered

end Buchi.S3.Param
