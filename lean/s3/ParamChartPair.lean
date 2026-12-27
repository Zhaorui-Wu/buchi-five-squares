import ParamRational
import ParamPrimitiveOrbit
import GeometricFrame

/-! A common rational parameter with both coordinate degrees controlled
by the original plane equation. -/
open MvPolynomial IntermediateField Module AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S4.Window
open Buchi.S3.Param
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {D : Type} [Field D] [Algebra AA D] {P : Binary} {x z : ℤ} {u v : D}

theorem Buchi.S3.Param.NoRationalInfinity.degreeZero (h : NoRationalInfinity P) :
    P.degreeOf 0 = P.totalDegree := by
  apply (degreeOf_le_totalDegree P 0).antisymm
  have hn := h 1 0 (.inl one_ne_zero)
  rw [homogeneousComponent_apply,map_sum] at hn
  obtain ⟨m,hm,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hm
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one] at he
  have hm₁ : m 1 = 0 := by
    by_contra hh
    exact he (by rw [Matrix.cons_val_zero,zero_pow hh,mul_zero,mul_zero])
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_two,hm₁,add_zero] at hd
  rw [← hd]
  exact le_degreeOf_of_mem_support _ hm

namespace Buchi.S4

theorem PointedPlane.rank_u [submoduleInProof_4 AA D]
    (h : PointedPlane P x z u v) (hinf : NoRationalInfinity P) :
    finrank AA⟮u⟯ D = P.totalDegree := by
  let e : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hi : Irreducible (map (algebraMap ℤ AA) (rename e P)) := by
    rw [map_rename]
    exact (MulEquiv.irreducible_iff (renameEquiv AA e)).mpr h.irreducible
  have hr : aeval ![v,u] (rename e P) = 0 := by
    rw [aeval_rename,show ![v,u] ∘ e = ![u,v] by funext i; fin_cases i <;> simp [e]]
    exact h.generic
  have hd := (NF.planeRank (rename e P) v u hi hr h.gen h.trans).2
  have de := degreeOf_rename_of_injective (p := P) e.injective 1
  rw [show e 1 = 0 by simp [e]] at de
  exact hd.trans (de.trans hinf.degreeOne)

variable [Algebra ℚ D] [IsScalarTower ℚ AA D]

theorem RationalCoordinate.mem {t a : D} (h : RationalCoordinate t a)
    (ht : Transcendental AA t) : a ∈ ℚ⟮t⟯ := by
  obtain ⟨p,q,hq,he,_⟩ := h
  rw [Polynomial.aeval_map_algebraMap,Polynomial.aeval_map_algebraMap] at he
  have ht' : Transcendental ℚ t := ht.of_tower_top (K := ℚ)
  have hq' : Polynomial.aeval t q ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp ht')).mpr hq
  exact (mem_adjoin_simple_iff ℚ a).mpr ⟨p,q,(eq_div_iff hq').mpr he⟩

theorem PointedPlane.chartPair [submoduleInProof_4 AA D]
    (h : PointedPlane P x z u v) (hg : genusImpl AA D = 0) (ho : PlaneOrbit P)
    (hd : P.totalDegree ≤ B) :
    ∃ t : D, Transcendental AA t ∧ AA⟮t⟯ = ⊤ ∧ u ∈ ℚ⟮t⟯ ∧ v ∈ ℚ⟮t⟯ ∧
      finrank AA⟮u⟯ D ≤ B ∧ finrank AA⟮v⟯ D ≤ B ∧ P.degreeOf 0 = P.totalDegree := by
  obtain ⟨_,t,_,htop,ht,_,hu,hv⟩ := h.rationalChart hg
  have h₀ := ho.noRational.degreeZero
  have h₁ := (h.power h₀).2.2.1
  exact ⟨t,ht,htop,hu.mem ht,hv.mem ht,(h.rank_u ho.noRational).le.trans hd,
    (h₁.trans h₀).le.trans hd,h₀⟩

#print axioms PointedPlane.chartPair
end Buchi.S4
