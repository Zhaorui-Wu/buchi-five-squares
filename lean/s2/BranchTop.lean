import BranchGeometryList

open MvPolynomial MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S2
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "emb" => HahnSeries.ofPowerSeries ℤ AA

/-- Clearing the denominator to the total degree leaves precisely the
top homogeneous part on the special fiber at infinity. -/
theorem branch_top (w x z : PowerSeries AA) (_hw : w ≠ 0) (hw0 : w.constantCoeff = 0)
    (a b : LaurentSeries AA) (hx : emb x = emb w * a) (hz : emb z = emb w * b)
    (F : MvPolynomial (Fin 2) ℤ) (hf : aeval ![a,b] F = 0) :
    aeval ![x.constantCoeff,z.constantCoeff] (homogeneousComponent F.totalDegree F) = 0 := by
  let term (d : Fin 2 →₀ ℕ) := w ^ (F.totalDegree - d.degree) *
    aeval ![x,z] (monomial d (F.coeff d))
  have hs : ∑ d ∈ F.support, term d = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    have he : (emb w)^F.totalDegree * aeval ![a,b] F = 0 := by rw [hf,mul_zero]
    rw [map_zero,← he,map_sum]
    conv_rhs => arg 2; rw [F.as_sum,aeval_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdeg : d.degree = d 0 + d 1 := by
      change d.sum (fun _ n => n) = _
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]
    have hpow : (emb w)^F.totalDegree =
        (emb w)^(F.totalDegree - d.degree) * ((emb w)^(d 0) * (emb w)^(d 1)) := by
      rw [← pow_add,← hdeg,← pow_add,
        Nat.sub_add_cancel (show d.degree ≤ F.totalDegree from le_totalDegree hd)]
    simp only [term,aeval_monomial,Finsupp.prod_pow,Fin.prod_univ_two,
      Matrix.cons_val_zero,Matrix.cons_val_one,eq_intCast,map_mul,map_pow,map_intCast,
      hx,hz,mul_pow]
    rw [hpow]
    ring
  have hc := congrArg PowerSeries.constantCoeff hs
  rw [map_sum,map_zero] at hc
  rw [homogeneousComponent_apply,aeval_sum,Finset.sum_filter]
  refine Eq.trans ?_ hc
  refine Finset.sum_congr rfl fun d hd => ?_
  by_cases h : d.degree = F.totalDegree
  · simp [h,term,aeval_monomial,Finsupp.prod_pow,Fin.prod_univ_two,eq_intCast]
  · have hl : d.degree < F.totalDegree := lt_of_le_of_ne (le_totalDegree hd) h
    simp [h,term,hw0,zero_pow (Nat.sub_pos_of_lt hl).ne']

#print axioms branch_top
end
end Buchi.S2
