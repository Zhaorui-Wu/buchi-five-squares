import Mathlib

/-! A length bound over the formal disc, by successively saturating one column. -/
namespace Buchi.S2
open PowerSeries Matrix Module
noncomputable section
variable {k W : Type} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W] {d : ℕ}
local notation "R" => PowerSeries k
local notation "V" => Fin d → R
local notation "Mat" => Matrix (Fin d) (Fin d) R

private lemma saturate_column (M : Mat) {n : ℕ} (h : M.det.order = ↑(n+1:ℕ)) :
    ∃ (j : Fin d) (c v : V), M *ᵥ c = (X:R) • v ∧ (M.updateCol j v).det.order = ↑n := by
  have hzero : constantCoeff M.det = 0 :=
    order_ne_zero_iff_constCoeff_eq_zero.mp (by rw [h]; simp)
  have hsing : (M.map constantCoeff).det = 0 :=
    (RingHom.map_det (PowerSeries.constantCoeff : R →+* k) M).symm.trans hzero
  obtain ⟨u, hu, hM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hsing
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  change u j ≠ 0 at hj
  let c : V := C ∘ u
  have hc : constantCoeff ∘ c = u := by funext i; simp [c]
  have hv (i : Fin d) : X ∣ (M *ᵥ c) i := by
    rw [X_dvd_iff, RingHom.map_mulVec, hc, hM]
    rfl
  choose v hv using hv
  have heq : M *ᵥ c = (X : R) • v := funext hv
  refine ⟨j,c,v,heq,?_⟩
  have hdet : X * (M.updateCol j v).det = c j * M.det := by
    rw [← det_updateCol_smul, ← heq]
    have hsum : M *ᵥ c = fun i => ∑ p, (c p) • M i p := by
      funext i
      simp [mulVec,dotProduct,mul_comm]
    rw [hsum, det_updateCol_sum, smul_eq_mul]
  have hu' : IsUnit (c j) := isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr (by simpa [c] using hj))
  have ho := congrArg PowerSeries.order hdet
  rw [order_mul, order_X, order_mul, order_zero_of_isUnit hu', zero_add, h,
    Nat.cast_add, Nat.cast_one, add_comm (n:ℕ∞)] at ho
  exact ENat.add_right_injective_of_ne_top (by simp : (1:ℕ∞) ≠ ⊤) ho

omit [FiniteDimensional k W] in
private lemma saturate_image (M : Mat) (L : (V) →ₗ[k] W) (hL : ∀ x, L (M *ᵥ x) = 0)
    (j : Fin d) (c v : V) (hv : M *ᵥ c = (X:R) • v) (x : V) :
    L ((M.updateCol j v) *ᵥ x) ∈ Submodule.span k {L v} := by
  rw [mulVec_eq_sum, map_sum]
  apply Submodule.sum_mem
  intro i _
  by_cases hij : i = j
  · subst i
    let r := x j
    have hd : X ∣ r - C (constantCoeff r) := X_dvd_iff.mpr (by simp)
    obtain ⟨s,hs⟩ := hd
    have hvec : MulOpposite.op (x j) • (M.updateCol j v)ᵀ j =
        (constantCoeff r) • v + M *ᵥ (s • c) := by
      rw [mulVec_smul, hv]
      funext p
      change (M.updateCol j v) p j * r = constantCoeff r • v p + s * (X * v p)
      rw [updateCol_self, smul_eq_C_mul, show r = C (constantCoeff r) + X*s from
        eq_add_of_sub_eq' hs]
      simp
      ring
    rw [hvec,map_add,map_smul,hL,add_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · have hcol : MulOpposite.op (x i) • (M.updateCol j v)ᵀ i =
        M *ᵥ Pi.single i (x i) := by
      rw [mulVec_single]
      funext p
      change (M.updateCol j v) p i * x i = M p i * x i
      rw [updateCol_ne hij]
    rw [hcol,hL]
    exact Submodule.zero_mem _

private theorem local_det_nat (n : ℕ) (M : Mat) (h : M.det.order = ↑n)
    (L : (V) →ₗ[k] W) (hs : Function.Surjective L) (hL : ∀ x, L (M *ᵥ x) = 0) :
    finrank k W ≤ n := by
  induction n generalizing M W with
  | zero =>
    have hunit : IsUnit M.det := isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr fun hz => order_ne_zero_iff_constCoeff_eq_zero.mpr hz
        (by simpa using h))
    have hm := mulVec_surjective_iff_isUnit.mpr ((M.isUnit_iff_isUnit_det).mpr hunit)
    have hall (w : W) : w = 0 := by
      obtain ⟨x,rfl⟩ := hs w
      obtain ⟨v,rfl⟩ := hm x
      exact hL v
    have : Subsingleton W := ⟨fun a b => (hall a).trans (hall b).symm⟩
    exact finrank_zero_of_subsingleton.le
  | succ n ih =>
    obtain ⟨j,c,v,hv,hn⟩ := saturate_column M h
    let S : Submodule k W := Submodule.span k {L v}
    have hq : finrank k (W ⧸ S) ≤ n := by
      refine ih (M.updateCol j v) hn (S.mkQ.comp L) (S.mkQ_surjective.comp hs) ?_
      exact fun x => (Submodule.Quotient.mk_eq_zero S).mpr (saturate_image M L hL j c v hv x)
    have hS : finrank k S ≤ 1 := (finrank_span_le_card {L v}).trans (by simp)
    rw [← S.finrank_quotient_add_finrank]
    exact Nat.add_le_add hq hS

/-- Every finite-dimensional quotient of the cokernel is bounded in dimension
by the determinant order. The quotient map need only be k-linear. -/
theorem local_det (M : Mat) (L : (V) →ₗ[k] W) (hs : Function.Surjective L)
    (hL : ∀ x, L (M.mulVec x) = 0) : (finrank k W : ℕ∞) ≤ M.det.order := by
  by_cases h : M.det.order = ⊤
  · rw [h]; exact le_top
  have h' := ENat.natCast_toNat h
  exact (ENat.natCast_le_natCast.mpr (local_det_nat _ M h'.symm L hs hL)).trans_eq h'

#print axioms local_det
end
end Buchi.S2

