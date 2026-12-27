import ParamRepresentatives
import ParamRecoverDegree
import ParameterRatioEval

/-! An affine coordinate of geometric degree one gives the complete pencil
using the two integral plane polynomials Xᵢ and 1. -/
namespace Buchi.S3.Param
open MvPolynomial IntermediateField Module
open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S4.Window Buchi.S2

local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra ℚ D] {u v t : D} {l : ℝ}

theorem representatives_linear (hl : 1 ≤ l) (i : Fin 2)
    (hb : Transcendental ℚ (![u,v] i)) {p q : Polynomial ℚ}
    (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1) (hn : Polynomial.aeval t q ≠ 0)
    (he : ![u,v] i = Polynomial.aeval t p / Polynomial.aeval t q) :
    Representatives u v t l := by
  let w : Fin 2 → Plane := ![X i, 1]
  refine ⟨1,w,Polynomial.aeval t q,by decide,by decide,hn,?_,?_,?_,?_⟩
  · rw [linearIndependent_fin2]
    have h₀ : aeval ![u,v] (w 0) = ![u,v] i := by simp [w]
    have h₁ : aeval ![u,v] (w 1) = 1 := by simp [w]
    rw [h₁, h₀]
    refine ⟨one_ne_zero, ?_⟩
    intro a h
    rw [Algebra.smul_def, mul_one] at h
    exact hb (h ▸ isAlgebraic_algebraMap a)
  · intro j
    fin_cases j
    · exact ⟨p,hp,by simpa [w] using he⟩
    · exact ⟨q,hq,by simp [w,div_self hn]⟩
  · intro j
    have hB : 1 ≤ B^3 := by decide
    fin_cases j <;> simp [w, hB]
  · intro j
    have hm : coeffMass (w j) = 1 := by
      fin_cases j
      · change coeffMass (X i : Plane) = 1
        rw [X, coeffMass_monomial, Int.cast_one, abs_one]
      · exact coeffMass_one _
    rw [hm]
    exact Real.one_le_exp (by positivity)

/-- A fractional linear function may initially be written with common factors. -/
theorem representatives_ratio (hl : 1 ≤ l) (i : Fin 2) (ht : Transcendental ℚ t)
    {p q : Polynomial ℚ} (h : LieRatio p q)
    (he : ![u,v] i = Polynomial.aeval t p / Polynomial.aeval t q) :
    Representatives u v t l := by
  let f (a b : ℚ) := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hf (a b : ℚ) : (f a b).natDegree ≤ 1 :=
    Polynomial.natDegree_add_le_of_degree_le
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X.le) (by simp)
  obtain ⟨_,a,b,c,d,_,hn,hf'⟩ := h.eval ht
  have hb : Transcendental ℚ (![u,v] i) := by rw [he]; exact (h.generator ht).1
  exact representatives_linear hl i hb (hf a b) (hf c d) (by simpa [f] using hn)
    (by simpa [f] using he.trans hf')

variable [Algebra AA D] [IsScalarTower ℚ AA D]

/-- No a priori transcendence hypothesis on the selected coordinate is needed:
at degree one it already generates the geometric function field. -/
theorem representatives_rank_one (hl : 1 ≤ l) (i : Fin 2)
    (ht : Transcendental AA t) (htop : AA⟮t⟯ = ⊤)
    (hi : ![u,v] i ∈ ℚ⟮t⟯) (hd : finrank AA⟮![u,v] i⟯ D = 1) :
    Representatives u v t l := by
  have hb : Transcendental AA (![u,v] i) := by
    intro ha
    have hle : AA⟮![u,v] i⟯ ≤ algebraicClosure AA D :=
      adjoin_simple_le_iff.mpr (mem_algebraicClosure_iff.mpr ha)
    rw [IntermediateField.finrank_eq_one_iff_eq_top.mp hd] at hle
    exact ht (mem_algebraicClosure_iff.mp (hle (show t ∈ (⊤ : IntermediateField AA D) from trivial)))
  obtain ⟨p,q,hp,hq,hn,he⟩ := recoverDegree ht htop hi hb hd.le
  have hx : Polynomial.aeval t q ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp (ht.of_tower_top ℚ))).mpr hn
  exact representatives_linear hl i (hb.of_tower_top ℚ) hp hq hx ((eq_div_iff hx).mpr he)

theorem representatives_line (hl : 1 ≤ l) (ht : Transcendental AA t) (htop : AA⟮t⟯ = ⊤)
    (hu : u ∈ ℚ⟮t⟯) (hv : v ∈ ℚ⟮t⟯)
    (hd : finrank AA⟮u⟯ D = 1 ∨ finrank AA⟮v⟯ D = 1) :
    Representatives u v t l := by
  rcases hd with hu' | hv'
  · exact representatives_rank_one hl 0 ht htop hu hu'
  · exact representatives_rank_one hl 1 ht htop hv hv'

#print axioms representatives_ratio
#print axioms representatives_line

end Buchi.S3.Param
