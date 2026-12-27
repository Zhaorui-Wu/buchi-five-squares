import MarkRootField
import SpecializeSamples
import TraceRankCharts

open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S4.Window Buchi.S4.Window.NF
open Polynomial PowerSeries
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers

variable {D : Type} [Field D] [Algebra AA D] {x z : ℤ} {u v f : D}
    {e : D →ₐ[AA] LaurentSeries AA} {M : Mark AA D} {r w : PowerSeries AA}
    {α β : AA} {n : ℕ}

/-- Specialize the monic polynomial in the complete local ring, without
    dividing by the discriminant of the plane presentation. -/
theorem TwoRoots.physical_equation (he : PhysicalChart x z u v e) (hr : TwoRoots e M r w)
    (p : Fin n → Polynomial AA)
    (hx : M.x = algebraMap AA D α * f + algebraMap AA D β)
    (hf : f^n + ∑ j : Fin n, aeval v (p j) * f^j.val = 0) :
    ∃ y : AA, (constantCoeff r)^2 / M.a = α*y + β ∧
      y^n + ∑ j : Fin n, (p j).eval (z:AA) * y^j.val = 0 := by
  let s := PowerSeries.map (algebraMap ℚ AA) (PowerSeries.C (z:ℚ) + PowerSeries.X)
  have hs : e v = HahnSeries.ofPowerSeries ℤ AA s := he.2
  have hc (c : AA) : e (algebraMap AA D c) = HahnSeries.C c := by
    rw [e.commutes,LaurentSeries.algebraMap_apply]
  let _ : Algebra (Polynomial AA) D := (aeval (R := AA) v).toRingHom.toAlgebra
  have hev : ∀ p, algebraMap (Polynomial AA) D p = aeval v p := fun _ => rfl
  obtain ⟨t,ht⟩ := germ_regular e.toRingHom hc hs hev (RR.integralAt_plane p hf _ hev)
  change e f = HahnSeries.ofPowerSeries ℤ AA t at ht
  have hrt : r^2 = PowerSeries.C M.a * (PowerSeries.C α * t + PowerSeries.C β) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [hr.1,Mark.first,hx,map_mul,map_add,map_mul,hc,hc,hc,ht]
    simp only [map_mul,map_add,HahnSeries.ofPowerSeries_C]
  refine ⟨constantCoeff t, ?_, ?_⟩
  · apply (div_eq_iff M.ha).mpr
    rw [mul_comm]
    simpa using congrArg PowerSeries.constantCoeff hrt
  have hh (c : AA) : algebraMap AA AA c = c := rfl
  have hg : t^n + ∑ j : Fin n, aeval s (p j) * t^j.val = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    have h := mapMonicEquation e p hf
    rw [ht,hs] at h
    simpa only [map_zero,map_add,map_pow,map_mul,map_sum,aeval_eq_sum_range,
      Algebra.smul_def,PowerSeries.algebraMap_apply,HahnSeries.ofPowerSeries_C,
      LaurentSeries.algebraMap_apply,hh] using h
  have hz : constantCoeff s = (z : AA) := by simp [s]
  simpa only [map_zero,map_add,map_pow,map_mul,map_sum,aeval_eq_sum_range,
    Algebra.smul_def,PowerSeries.algebraMap_apply,PowerSeries.constantCoeff_C,
    hz,hh,Polynomial.eval_eq_sum_range] using congrArg PowerSeries.constantCoeff hg

/-- Only the coefficients after the affine scaling and specialization
    have to be integral. No integrality of the unscaled root is required. -/
theorem TwoRoots.physical_integral_at (he : PhysicalChart x z u v e) (hr : TwoRoots e M r w)
    (p : Fin n → Polynomial AA)
    (hx : M.x = algebraMap AA D α * f + algebraMap AA D β)
    (hf : f^n + ∑ j : Fin n, aeval v (p j) * f^j.val = 0)
    (hb : IsIntegral ℤ β)
    (hp : ∀ j, IsIntegral ℤ (α^(n-j.val) * (p j).eval (z:AA))) :
    IsIntegral ℤ ((constantCoeff r)^2 / M.a) := by
  obtain ⟨y,hxy,hy⟩ := hr.physical_equation he p hx hf
  rw [hxy]
  refine IsIntegral.add ?_ hb
  have h : (α*y)^n + ∑ j : Fin n, α^(n-j.val) * (p j).eval (z:AA) * (α*y)^j.val = 0 := by
    rw [mul_pow]
    convert congrArg (fun t => α^n * t) hy using 1
    · simp only [mul_add,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow,mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel j.isLt.le]
    · exact (mul_zero _).symm
  simpa using integralRoot (d := 1) (fun j : Fin n => α^(n-j.val) * (p j).eval (z:AA))
    (by simpa using hp) h

private theorem weighted_eval (p : Polynomial AA) (a : AA)
    (hp : ∀ i ∈ p.support, IsIntegral ℤ (a * p.coeff i)) (t : ℤ) :
    IsIntegral ℤ (a * p.eval (t:AA)) := by
  rw [eval_eq_sum_range,Finset.mul_sum]
  apply IsIntegral.sum
  intro i _
  by_cases hi : i ∈ p.support
  · rw [← mul_assoc]
    exact (hp i hi).mul ((isIntegral_intCast t).pow i)
  · simpa [notMem_support_iff.mp hi] using (isIntegral_zero : IsIntegral ℤ (0 : AA))

theorem TwoRoots.physical_integral (he : PhysicalChart x z u v e) (hr : TwoRoots e M r w)
    (p : Fin n → Polynomial AA)
    (hx : M.x = algebraMap AA D α * f + algebraMap AA D β)
    (hf : f^n + ∑ j : Fin n, aeval v (p j) * f^j.val = 0)
    (hb : IsIntegral ℤ β)
    (hp : ∀ j, ∀ i ∈ (p j).support, IsIntegral ℤ (α^(n-j.val) * (p j).coeff i)) :
    IsIntegral ℤ ((constantCoeff r)^2 / M.a) :=
  hr.physical_integral_at he p hx hf hb (fun j => weighted_eval (p j) _ (hp j) z)

#print axioms TwoRoots.physical_integral

/-- Clear the norm coefficients by d, then apply an integral affine change
    to the cleared coordinate. -/
theorem TwoRoots.physical_integral_cleared (he : PhysicalChart x z u v e)
    (hr : TwoRoots e M r w) (p : Fin n → Polynomial AA) (d : ℕ)
    (hx : M.x = algebraMap AA D (α*(d:AA)) * f + algebraMap AA D β)
    (hf : f^n + ∑ j : Fin n, aeval v (p j) * f^j.val = 0)
    (ha : IsIntegral ℤ α) (hb : IsIntegral ℤ β)
    (hp : ∀ j, ∀ i ∈ (p j).support, IsIntegral ℤ ((d:AA) * (p j).coeff i)) :
    IsIntegral ℤ ((constantCoeff r)^2 / M.a) := by
  obtain ⟨y,hxy,hy⟩ := hr.physical_equation he p hx hf
  rw [hxy,mul_assoc]
  exact (ha.mul (integralRoot (fun j => (p j).eval (z:AA))
    (fun j => weighted_eval (p j) _ (hp j) z) hy)).add hb

#print axioms TwoRoots.physical_integral_cleared

/-- A marked norm supplies a single small ordinary denominator, chosen
    before the physical chart, and valid also on exceptional fibers. -/
theorem Window.NF.MarkedNorm.physical_denominator {l : ℝ}
    (hm : MarkedNorm v M l) (hl : 1 ≤ l) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp (3*((B:ℝ)^72*l)) ∧
      ∀ {x z : ℤ} {u : D} {e : D →ₐ[AA] LaurentSeries AA} {r w : PowerSeries AA},
        PhysicalChart x z u v e → TwoRoots e M r w →
        IsIntegral ℤ ((d:AA) * ((constantCoeff r)^2 / M.a)) := by
  obtain ⟨_,f,a,b,m,p,hx,ha,hb,hm,hk,hc,hf⟩ := hm
  obtain ⟨da,hda⟩ := smallConstant hl ha
  obtain ⟨db,hdb⟩ := smallConstant hl hb
  obtain ⟨dp,hdp⟩ := smallCoefficients p hm hl hc
  have hm₀ : 0 < m := by
    by_contra! h
    have : m = 0 := Nat.eq_zero_of_le_zero h
    subst m
    simp at hf
  have hd := hdp ⟨0,hm₀⟩ 0 (Nat.zero_le _)
  refine ⟨da*dp*db, Nat.mul_pos (Nat.mul_pos hda.pos hd.pos) hdb.pos, ?_, ?_⟩
  · rw [Nat.cast_mul,Nat.cast_mul]
    convert mul_le_mul (mul_le_mul hda.den hd.den (by positivity) (by positivity))
      hdb.den (by positivity) (by positivity) using 1
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  intro x z u e r w he hr
  obtain ⟨y,hxy,hy⟩ := hr.physical_equation he p hx hf
  have hi : IsIntegral ℤ ((dp:AA)*y) := by
    refine integralRoot (fun j => (p j).eval (z:AA)) (fun j => ?_) hy
    apply weighted_eval
    intro i hi
    exact (hdp j i ((le_natDegree_of_mem_supp _ hi).trans (hk j))).integral
  rw [hxy,Nat.cast_mul,Nat.cast_mul]
  convert (((hda.integral.mul hi).mul (isIntegral_natCast db)).add
    (((isIntegral_natCast da).mul (isIntegral_natCast dp)).mul hdb.integral)) using 1
  ring

#print axioms Window.NF.MarkedNorm.physical_denominator

end
end Buchi.S4
