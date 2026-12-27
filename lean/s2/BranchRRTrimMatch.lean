import BranchLinear
import BranchRRMatch
import BranchRRTrim

/-! Carry the three matched local coordinates to the same pencil,
including the constant shear, and add the contacts over a fiber. -/
open AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S2
open FourBranch
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "emb" => HahnSeries.ofPowerSeries ℤ AA
variable {D : Type} [Field D] [Algebra AA D]
  {b : Fin 5 → D} {T : Finset (valuationSubringInProof AA D)}
  {P : ↥T → FourBranch AA}
variable [submoduleInProof_4 AA D]

theorem BranchList.rrMatch (h : BranchList b T P) (a c d e : Mark)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hae : a.1 ≠ e.1)
    (t : AA) (n : ↥T)
    (hm : markValue b c - markValue b a ∈ pImpl (planeDivisor b a c d e))
    (hn : markValue b d - markValue b a + algebraMap AA D t * (markValue b e - markValue b a) ∈
      pImpl (planeDivisor b a c d e))
    (hh : markValue b e - markValue b a ∈ pImpl (planeDivisor b a c d e))
    (x y z : PowerSeries AA)
    (hv : ∃ τ θ : PowerSeries AA, τ.constantCoeff = 0 ∧ θ.constantCoeff ≠ 0 ∧
      Van (trim ((P n).delta a c) ((P n).quad a c d e) - θ*x.subst τ)
        ((P n).cubic a c d e).order.toNat ∧
      Van (trim ((P n).delta a d) ((P n).quad a c d e) - θ*y.subst τ)
        ((P n).cubic a c d e).order.toNat ∧
      Van (trim ((P n).delta a e) ((P n).quad a c d e) - θ*z.subst τ)
        ((P n).cubic a c d e).order.toNat) :
    ∃ (ι : D →ₐ[AA] LaurentSeries AA) (ho : ∀ f ≠ 0, (ι f).order = n.val.valuationIdentity f)
      (τ : PowerSeries AA),
      RRMatch (S := planeDivisor b a c d e) ⟨_,hm⟩ ⟨_,hn⟩ ⟨_,hh⟩ n.val ι ho
        x (y+PowerSeries.C t*z) z τ ((P n).cubic a c d e).order.toNat := by
  obtain ⟨τ,θ,hτ,hθ,hx,hy,hz⟩ := hv
  obtain ⟨ι,ho,hw,_,hY⟩ := h.expansion n
  let S := planeDivisor b a c d e
  let u := (P n).w.divXPowOrder
  let G := rrGerm S n.val ι ho
  have hs : S n.val = ((P n).w.order.toNat:ℤ) - (P n).quad a c d e :=
    h.planeDivisor_contact a c d e hac had hae n
  have hroot (j : Mark) : emb ((P n).root j) = emb (P n).w * ι (markValue b j) := by
    unfold FourBranch.root markValue
    split <;> simp only [map_sub,map_neg,map_mul,map_natCast,hY] <;> ring
  have hd (j : Mark) (haj : a.1 ≠ j.1) (hj : (P n).quad a c d e ≤ (P n).dist a j)
      (hmj : markValue b j - markValue b a ∈ pImpl S) :
      u * G ⟨_,hmj⟩ = trim ((P n).delta a j) ((P n).quad a c d e) := by
    apply rr_trim S n.val ι ho _ _ hs _ _ (((P n).van_delta a j haj).weaken hj)
    simp only [delta,map_sub,hroot,mul_sub]
  have hmd : markValue b d - markValue b a ∈ pImpl S := by
    have hc := (pImpl S).smul_mem t hh
    rw [Algebra.smul_def] at hc
    simpa only [add_sub_cancel_right] using (pImpl S).sub_mem hn hc
  have hf := hd c hac (by unfold quad tri; omega) hm
  have hg := hd d had (by unfold quad tri; omega) hmd
  have hk := hd e hae (by unfold quad tri; omega) hh
  have hm' : u * G ⟨_,hn⟩ =
      trim ((P n).delta a d) ((P n).quad a c d e) +
      PowerSeries.C t * trim ((P n).delta a e) ((P n).quad a c d e) := by
    have he' : (⟨_,hn⟩ : pImpl S) = (⟨_,hmd⟩ : pImpl S) + t • (⟨_,hh⟩ : pImpl S) := by
      apply Subtype.ext
      simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,Algebra.smul_def]
    rw [he',map_add,map_smul,PowerSeries.smul_eq_C_mul,mul_add,hg,mul_left_comm u,hk]
  have hu : u.constantCoeff ≠ 0 := mt PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp hw
  refine ⟨ι,ho,τ,hτ,u,θ,hu,hθ,?_,?_,?_⟩
  · change Van (u * G ⟨_,hm⟩ - _) _
    rw [hf]
    exact hx
  · change Van (u * G ⟨_,hn⟩ - _) _
    rw [hm',PowerSeries.subst_add (PowerSeries.HasSubst.of_constantCoeff_zero' hτ),
      PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero' hτ),PowerSeries.subst_C,
      show (MvPowerSeries.C t : PowerSeries AA) = PowerSeries.C t from rfl,
      mul_add,mul_left_comm θ (PowerSeries.C t),add_sub_add_comm,← mul_sub]
    exact hy.add (hz.left _)
  · change Van (u * G ⟨_,hh⟩ - _) _
    rw [hk]
    exact hz

#print axioms BranchList.rrMatch
theorem BranchList.rrVan (h : BranchList b T P) (a c d e : Mark)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hae : a.1 ≠ e.1)
    (t : AA)
    (hm : markValue b c - markValue b a ∈ pImpl (planeDivisor b a c d e))
    (hn : markValue b d - markValue b a + algebraMap AA D t * (markValue b e - markValue b a) ∈
      pImpl (planeDivisor b a c d e))
    (hh : markValue b e - markValue b a ∈ pImpl (planeDivisor b a c d e))
    (x y z : PowerSeries AA)
    (Q : MvPolynomial (Fin 3) AA)
    (hQ : RRLocal (planeDivisor b a c d e) (markValue b c - markValue b a)
      (markValue b d - markValue b a + algebraMap AA D t * (markValue b e - markValue b a))
      (markValue b e - markValue b a) Q)
    (C : ↥T → Prop) [DecidablePred C]
    (hv : ∀ n, C n → ∃ τ θ : PowerSeries AA, τ.constantCoeff = 0 ∧ θ.constantCoeff ≠ 0 ∧
      Van (trim ((P n).delta a c) ((P n).quad a c d e) - θ*x.subst τ)
        ((P n).cubic a c d e).order.toNat ∧
      Van (trim ((P n).delta a d) ((P n).quad a c d e) - θ*y.subst τ)
        ((P n).cubic a c d e).order.toNat ∧
      Van (trim ((P n).delta a e) ((P n).quad a c d e) - θ*z.subst τ)
        ((P n).cubic a c d e).order.toNat) :
    Van (MvPolynomial.aeval ![x,y+PowerSeries.C t*z,z] Q)
      (∑ i with C i, (intersection P a c d e i).toNat) := by
  let R := Finset.univ.filter C
  let p := fun n : ↥R => n.val.val
  have hp : Function.Injective p := fun _ _ h' => Subtype.ext (Subtype.ext h')
  choose ι ho τ hr using fun n : ↥R =>
    h.rrMatch a c d e hac had hae t n.val hm hn hh x y z (hv _ (Finset.mem_filter.mp n.property).2)
  have hu := hQ hm hn hh p hp ι ho x (y+PowerSeries.C t*z) z τ
    (fun n => ((P n.val).cubic a c d e).order.toNat) hr
  rw [Finset.sum_coe_sort R (fun i => ((P i).cubic a c d e).order.toNat)] at hu
  simpa only [Van,intersection,Int.toNat_natCast,R] using hu

#print axioms BranchList.rrVan

end
end Buchi.S2
