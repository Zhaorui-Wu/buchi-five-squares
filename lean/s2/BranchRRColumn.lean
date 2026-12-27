import Mathlib
import BranchRRMatch

/-! Passing the global matrix relations through each local trivialization.
The same auxiliary twist appears on both sides and cancels identically. -/
open AlgebraicFunctionFields.V Module PowerSeries
namespace Buchi.S2
open FourBranch
noncomputable section
variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]
    {S U : Dv k F} {d : ℕ} {f g h : pImpl S}
    {p : valuationSubringInProof k F} {ι : F →ₐ[k] LaurentSeries k}
    {ho : ∀ a ≠ 0, (ι a).order = p.valuationIdentity a}
    {x y z τ : k⟦X⟧} {e : ℕ}
local notation "emb" => HahnSeries.ofPowerSeries ℤ k

set_option maxHeartbeats 600000 in
theorem rrMatched_col (hm : RRMatch f g h p ι ho x y z τ e)
    (w : Basis (Fin d) k (pImpl (S+U))) (A B : Matrix (Fin d) (Fin d) k)
    (j : Fin d)
    (he : h.val * (w j).val = f.val * (∑ i, algebraMap k F (A i j) * (w i).val) +
      g.val * (∑ i, algebraMap k F (B i j) * (w i).val)) :
    Van (∑ l, subst τ (MvPolynomial.aeval ![x,y,z] (rrMatrix A B l j)) *
      rrGerm (S+U) p ι ho (w l)) e := by
  obtain ⟨ht,u,θ,_,hθ,hx,hy,hz⟩ := hm
  let r (i : Fin d) := rrGerm (S+U) p ι ho (w i)
  let c (M : Matrix (Fin d) (Fin d) k) := ∑ i, C (M i j) * r i
  have hc (M : Matrix (Fin d) (Fin d) k) :
      emb (c M) = HahnSeries.single ((S+U) p) 1 *
        ι (∑ i, algebraMap k F (M i j) * (w i).val) := by
    unfold c r
    rw [map_sum,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,rrGerm_spec,HahnSeries.ofPowerSeries_C,map_mul,ι.commutes,
      LaurentSeries.algebraMap_apply]
    ring
  have hr : rrGerm S p ι ho h * r j =
      rrGerm S p ι ho f * c A + rrGerm S p ι ho g * c B := by
    apply HahnSeries.ofPowerSeries_injective (Γ:=ℤ)
    rw [map_mul,map_add,map_mul,map_mul,hc,hc,rrGerm_spec,rrGerm_spec,rrGerm_spec,rrGerm_spec]
    have ha := congrArg ι he
    rw [map_mul,map_add,map_mul,map_mul] at ha
    rw [mul_mul_mul_comm,mul_mul_mul_comm _ _ _ (ι (∑ i, algebraMap k F (A i j) * (w i).val)),
      mul_mul_mul_comm _ _ _ (ι (∑ i, algebraMap k F (B i j) * (w i).val)),ha,mul_add]
  have hv : Van (θ * (z.subst τ * r j - x.subst τ * c A - y.subst τ * c B)) e := by
    have hw := (((hx.right (c A)).add (hy.right (c B))).sub (hz.right (r j)))
    convert hw using 1
    linear_combination u * hr
  have hs := HasSubst.of_constantCoeff_zero' ht
  have ha (M : Matrix (Fin d) (Fin d) k) (s : k⟦X⟧) :
      ∑ i, (C (M i j) * s) * r i = s * c M := by
    unfold c
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  change Van (∑ l, subst τ (MvPolynomial.aeval ![x,y,z] (rrMatrix A B l j)) * r l) e
  simp only [rrMatrix,Matrix.of_apply,map_sub,map_mul,MvPolynomial.aeval_C,
    MvPolynomial.aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one,show ![x,y,z] 2 = z from rfl,
    show algebraMap k (PowerSeries k) = C from rfl,subst_sub hs,subst_mul hs,subst_C,sub_mul,
    Finset.sum_sub_distrib]
  change Van ((∑ i, C ((1 : Matrix (Fin d) (Fin d) k) i j) * z.subst τ * r i) -
    (∑ i, C (A i j) * x.subst τ * r i) - (∑ i, C (B i j) * y.subst τ * r i)) e
  rw [ha 1 (z.subst τ),ha A (x.subst τ),ha B (y.subst τ)]
  have h1 : c 1 = r j := by simp [c,Matrix.one_apply]
  rw [h1]
  exact hv.cancel hθ

#print axioms rrMatched_col
end
end Buchi.S2
