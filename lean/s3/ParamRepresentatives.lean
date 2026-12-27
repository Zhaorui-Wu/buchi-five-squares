import ParamTableQ
import ParameterSmallTable
import ParamTableMass

open MvPolynomial IntermediateField Module AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S4 Buchi.S4.Window Buchi.S4.Window.NF Buchi.S2
namespace Buchi.S3.Param
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D} {d : ℕ} {l : ℝ}
  {I : Type} [Fintype I]

variable [Algebra ℚ D] [IsScalarTower ℚ AA D] {t : D}

def Representatives (u v t : D) (l : ℝ) : Prop :=
  ∃ (a : ℕ) (w : Fin (a+1) → Plane) (c : D), 0 < a ∧ a ≤ B ∧ c ≠ 0 ∧
    LinearIndependent ℚ (fun i => aeval ![u,v] (w i)) ∧
    (∀ i, ∃ p : Polynomial ℚ, p.natDegree ≤ a ∧
      aeval ![u,v] (w i) = Polynomial.aeval t p / c) ∧
    (∀ i, (w i).totalDegree ≤ B^3) ∧
    (∀ i, coeffMass (w i) ≤ Real.exp ((B:ℝ)^19*l))

theorem parameter_of_representatives (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree) (hp : P.totalDegree ≤ B) (hL : 1 + coeffLogSup P ≤ l)
    (htr : Transcendental AA t) (data : Representatives u v t l) :
    HasSmallParameter AA ![u,v] t (B^3) l := by
  obtain ⟨a,w,c,ha,ha',hc,hi,hr,hd,hm⟩ := data
  obtain ⟨hl,_,_⟩ := planeHeight P hL
  let F := fun i : Fin (a+1) × Fin (a+1) => w i.1 * w i.2
  have hf (i) : (F i).totalDegree ≤ B^5 :=
    (totalDegree_mul ..).trans ((add_le_add (hd i.1) (hd i.2)).trans (by decide))
  have hm' (i) : coeffMass (F i) ≤ Real.exp (2*(B:ℝ)^19*l) := by
    apply le_trans (coeffMass_mul ..)
    rw [show 2*(B:ℝ)^19*l = (B:ℝ)^19*l + (B:ℝ)^19*l by ring,Real.exp_add]
    exact mul_le_mul (hm i.1) (hm i.2) (coeffMass_nonneg _) (Real.exp_pos _).le
  refine smallParameter_of_table (relTable P (B^5) F) ha ha' hl htr hc hi hr hd hm ?_
    (relTable_mass h ht hp hL F hf le_rfl (le_refl 19) hm')
  intro y
  simpa only [F,map_mul] using relTable_iff h ht F hf y

#print axioms parameter_of_representatives
end
end Buchi.S3.Param
