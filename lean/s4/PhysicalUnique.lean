import ParamChart

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
local notation "A" => PowerSeries ℚ

private theorem chart_eval {R S : Type} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S]
    (φ : R →+* S) (a b : R) (P : Plane) :
    φ (aeval ![a,b] P) = aeval ![φ a,φ b] P := by
  rw [aeval_def,aeval_def,eval₂_comp_left,
    Subsingleton.elim (φ.comp (algebraMap ℤ R)) (algebraMap ℤ S)]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem chart_constant {s v : A} {x z : ℤ}
    (hs : s.constantCoeff = x) (hv : v.constantCoeff = z) (P : Plane) :
    PowerSeries.constantCoeff (aeval ![s,v] P) = ((eval ![x,z] P : ℤ) : ℚ) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq,Int.cast_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,Int.cast_mul,aeval_X,eval_X]
    fin_cases i <;> simp [hs,hv]

/-- The divided difference specializes to the partial derivative when
the two first-coordinate series have the same residue. -/
private theorem chart_secant {s t v : A} {x z : ℤ}
    (hs : s.constantCoeff = x) (ht : t.constantCoeff = x) (hv : v.constantCoeff = z)
    (P : Plane) : ∃ q : A,
      aeval ![t,v] P - aeval ![s,v] P = (t-s)*q ∧
      q.constantCoeff = ((eval ![x,z] (pderiv 0 P) : ℤ) : ℚ) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0,by simp,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,ha,ha'⟩ := hp
    obtain ⟨b,hb,hb'⟩ := hq
    refine ⟨a+b,?_,?_⟩
    · rw [map_add,map_add,mul_add,← ha,← hb]
      ring
    · rw [map_add,ha',hb',map_add,map_add,Int.cast_add]
  | mul_X p i hp =>
    obtain ⟨q,hq,hq'⟩ := hp
    fin_cases i
    · refine ⟨q*t + aeval ![s,v] p,?_,?_⟩
      · simp only [map_mul,aeval_X,Matrix.cons_val_zero,Fin.zero_eta]
        rw [mul_add,← mul_assoc,← hq]
        ring
      · simp [hq',ht,chart_constant hs hv,add_comm,mul_comm]
    · refine ⟨q*v,?_,?_⟩
      · simp [← mul_assoc,← hq,sub_mul]
      · simp [hq',hv,mul_comm]

theorem plane_implicit_unique {s t v : A} {x z : ℤ} {P : Plane}
    (hd : eval ![x,z] (pderiv 0 P) ≠ 0)
    (hs : s.constantCoeff = x) (ht : t.constantCoeff = x) (hv : v.constantCoeff = z)
    (hp : aeval ![s,v] P = 0) (hp' : aeval ![t,v] P = 0) : s = t := by
  obtain ⟨q,hq,hc⟩ := chart_secant hs ht hv P
  have hn : q ≠ 0 := by
    intro h
    rw [h,map_zero] at hc
    exact hd (by exact_mod_cast hc.symm)
  rw [hp,hp',sub_zero] at hq
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hq.symm).resolve_right hn)).symm

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
    {P : Plane} {x z : ℤ} {u v : D} {e f : D →ₐ[AA] LaurentSeries AA}

theorem PointedPlane.unique_chart (h : PointedPlane P x z u v)
    (he : PhysicalChart x z u v e) (hf : PhysicalChart x z u v f) : e = f := by
  let b := PowerSeries.C (z:ℚ) + PowerSeries.X
  have root (g : D →ₐ[AA] LaurentSeries AA) (s : A)
      (hs : g u = rationalGerm s) (hb : g v = rationalGerm b) : aeval ![s,b] P = 0 := by
    apply germ_injective
    refine (chart_eval rationalGerm s b P).trans ?_
    rw [← hs,← hb,map_zero]
    exact (chart_eval g.toRingHom u v P).symm.trans
      ((congrArg g.toRingHom h.generic).trans (map_zero _))
  obtain ⟨s,hs,hx⟩ := he.1
  obtain ⟨t,ht,hx'⟩ := hf.1
  have heq := plane_implicit_unique h.smooth hx hx' (v := b) (by simp [b])
    (root e s hs he.2) (root f t ht hf.2)
  have hu : e u = f u := by rw [hs,ht,heq]
  have hv : e v = f v := he.2.trans hf.2.symm
  ext a : 1
  have ha : a ∈ AA⟮u,v⟯ := by rw [h.gen]; exact mem_top
  induction ha using IntermediateField.adjoin_induction with
  | mem a ha =>
    rcases Set.mem_insert_iff.mp ha with h|h
    · rw [h,hu]
    · rw [Set.mem_singleton_iff.mp h,hv]
  | algebraMap c => rw [e.commutes,f.commutes]
  | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb]
  | mul _ _ _ _ ha hb => rw [map_mul,map_mul,ha,hb]
  | inv _ _ ha => rw [map_inv₀,map_inv₀,ha]

#print axioms PointedPlane.unique_chart
end
end Buchi.S4
