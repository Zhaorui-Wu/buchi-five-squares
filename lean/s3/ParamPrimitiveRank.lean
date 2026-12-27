import ParamPrimitiveDegree
import PlanePowerBasis
import GenusZeroDegree

open MvPolynomial IntermediateField Module Buchi.S4 Buchi.S4.Window
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S3.Param
local notation "KA" => AlgebraicNumbers

variable {E : Type} [Field E] [Algebra KA E] {t : E} {v : Fin 2 → E}
  {A : Fractions} {F W U V : Binary} {x y : ℚ} {a : ℕ}

theorem NoRationalInfinity.degreeOne (hinf : NoRationalInfinity F) :
    F.degreeOf 1 = F.totalDegree := by
  apply (degreeOf_le_totalDegree F 1).antisymm
  have h := hinf 0 1 (.inr one_ne_zero)
  rw [homogeneousComponent_apply, map_sum] at h
  obtain ⟨m, hm, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hm
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at he
  have hm₀ : m 0 = 0 := by
    by_contra hh
    exact he (by rw [zero_pow hh,zero_mul,mul_zero])
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, hm₀, zero_add] at hd
  rw [← hd]
  exact le_degreeOf_of_mem_support _ hm

theorem Graph.planeRank (hg : Graph A F x y t v)
    (hi : Irreducible (overKA F)) (hinf : NoRationalInfinity F)
    (hgen : KA⟮v 0,v 1⟯ = ⊤) :
    finrank KA⟮v 0⟯ E = F.totalDegree := by
  let e : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hi' : Irreducible (overKA (rename e F)) := by
    rw [overKA, map_rename]
    exact (MulEquiv.irreducible_iff (renameEquiv KA e)).mpr hi
  have hr : aeval ![v 1, v 0] (rename e F) = 0 := by
    rw [aeval_rename, show ![v 1,v 0] ∘ e = v by funext i; fin_cases i <;> simp [e]]
    have he := hg.2.2.1
    rw [overKA, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq ℤ KA E] at he
    exact he
  have hd := (NF.planeRank (rename e F) (v 1) (v 0) hi' hr hgen hg.2.1).2
  have de := degreeOf_rename_of_injective (p := F) e.injective 1
  rw [show e 1 = 0 by simp [e]] at de
  exact hd.trans (de.trans hinf.degreeOne)

open Polynomial

theorem PrimitiveMap.degree_ge (h : PrimitiveMap W U V t v)
    (ht : Transcendental KA t) (hW : W.IsHomogeneous a) (hU : U.IsHomogeneous a)
    {p q : KA[X]} (hc : IsCoprime p q)
    (he : v 0 * Polynomial.aeval t q = Polynomial.aeval t p) :
    max p.natDegree q.natDegree ≤ a := by
  let w := (affine W).map (algebraMap ℤ KA)
  let u := (affine U).map (algebraMap ℤ KA)
  have hw : w ≠ 0 :=
    (Polynomial.map_eq_zero_iff (FaithfulSMul.algebraMap_injective ℤ KA)).not.mpr h.nonzero
  have hd : q * u = p * w := by
    apply transcendental_iff_injective.mp ht
    simp only [w, u, _root_.map_mul,
      ← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ KA E).symm, ← he, ← h.fst]
    ring
  refine max_le ?_ ?_
  · by_cases hu : u = 0
    · rw [hu,mul_zero] at hd
      rw [(mul_eq_zero.mp hd.symm).resolve_right hw, natDegree_zero]
      exact Nat.zero_le _
    have hp : p ∣ q*u := ⟨w,hd⟩
    exact (natDegree_le_of_dvd (hc.dvd_of_dvd_mul_left hp) hu).trans
      (natDegree_map_le.trans (affineDegree hU))
  · have hq : q ∣ p*w := ⟨u,hd.symm⟩
    exact (natDegree_le_of_dvd (hc.symm.dvd_of_dvd_mul_left hq) hw).trans
      (natDegree_map_le.trans (affineDegree hW))

/-- A proper rational parametrization has exactly the plane degree. -/
theorem Graph.exactDegree (hg : Graph A F x y t v)
    (hi : Irreducible (overKA F)) (hinf : NoRationalInfinity F)
    (hgen : KA⟮v 0,v 1⟯ = ⊤) (htop : KA⟮t⟯ = ⊤) :
    ∃ W U V : Binary, PrimitiveMap W U V t v ∧ W.IsHomogeneous F.totalDegree ∧
      U.IsHomogeneous F.totalDegree ∧ V.IsHomogeneous F.totalDegree ∧
      GeometricPoles F W U V := by
  obtain ⟨p,q,hq,he,hd,hc⟩ := genusZeroDegreeExact hg.1 htop (v 0)
  obtain ⟨a,W,U,V,h,_,ha,hW,hU,hV,hp⟩ := hg.degreeBound hinf hq he
  have hb := h.degree_ge hg.1 hW hU hc he
  have heq : a = F.totalDegree :=
    ((ha.trans (le_max_right _ _)).antisymm hb).trans
      (hd.trans (hg.planeRank hi hinf hgen))
  subst a
  exact ⟨W,U,V,h,hW,hU,hV,hp⟩

#print axioms Graph.exactDegree
end Buchi.S3.Param
