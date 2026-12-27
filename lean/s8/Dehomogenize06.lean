import Homogenize06

open BuchiS8 MvPolynomial WittVector
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace Arithmetic.WittCoordinateVanishing.Buchi06
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def remaining : Set Pos := {v | v.1.2 = 0 ∨ v.1.1.val = 2}
def basePair : Set XY := {v | v.1.2 = 0}

def dehom (z : WittVector p K) : MvPolynomial Pos K →ₐ[K] MvPolynomial XY K :=
  ev K (depInProof 3 22) (chart (WittVector.map C z) (aevalIdentity p (depInProof 2 22) K))

def x0 (i : Fin 2) : XY := ⟨(i,0),show 0 < 22 by decide⟩
def oldX (i : Fin 2) : Pos := ⟨(i.castSucc,0),show 0 < 22 by decide⟩
def oldZ (j : ℕ) (hj : j < 22) : Pos := ⟨(2,j),hj⟩

theorem dehom_X0 (z : WittVector p K) (i : Fin 2) :
    dehom z (X (oldX i)) = C (z.coeff 0) * X (x0 i) := by
  rw [dehom, ev, aeval_X]
  change (chart _ _ i.castSucc).coeff 0 = _
  rw [chart_first, mul_coeff_zero, map_coeff, aevalIdentity, coeff_mk,
    dite_eq_left (show 0 < 22 by decide)]
  rfl

theorem dehom_Z (z : WittVector p K) (j : ℕ) (hj : j < 22) :
    dehom z (X (oldZ j hj)) = C (z.coeff j) := by
  rw [dehom, ev, aeval_X]
  change (chart _ _ 2).coeff j = _
  rw [chart_last, map_coeff]

private theorem remaining_cases (v : Pos) (hv : v ∈ remaining) :
    (∃ i, v = oldX i) ∨ (∃ j hj, v = oldZ j hj) := by
  rcases v with ⟨⟨i,j⟩, hj⟩
  change j = 0 ∨ i.val = 2 at hv
  by_cases hl : i.val = 2
  · exact .inr ⟨j,hj,Subtype.ext (Prod.ext (Fin.ext hl) rfl)⟩
  · exact .inl ⟨⟨i.val, by omega⟩,Subtype.ext (Prod.ext (Fin.ext rfl) (hv.resolve_right hl))⟩

theorem dehom_supported (z : WittVector p K) (G : MvPolynomial Pos K)
    (hs : G ∈ supported K remaining) : dehom z G ∈ supported K basePair := by
  suffices supported K remaining ≤ (supported K basePair).comap (dehom z) from this hs
  rw [supported_eq_adjoin_X, Algebra.adjoin_le_iff]
  rintro _ ⟨v,hv,rfl⟩
  change dehom z (X v) ∈ supported K basePair
  rcases remaining_cases v hv with ⟨i,rfl⟩ | ⟨j,hj,rfl⟩
  · rw [dehom_X0]
    exact (supported K basePair).mul_mem ((supported K basePair).algebraMap_mem _)
      (X_mem_supported.mpr rfl)
  · rw [dehom_Z]
    exact (supported K basePair).algebraMap_mem _

/-- Choose a point where Z₀·G is nonzero. The two base coordinates can
    then be divided by Z₀, which realizes that point after substitution. -/
theorem choose_dehom (p : ℕ) [Fact p.Prime] [Infinite K] (G : MvPolynomial Pos K)
    (hn : G ≠ 0) (hs : G ∈ supported K remaining) :
    ∃ z : WittVector p K, z.coeff 0 ≠ 0 ∧ dehom z G ≠ 0 := by
  have h : (X zBase : MvPolynomial Pos K) * G ≠ 0 := mul_ne_zero (X_ne_zero _) hn
  rw [Ne, MvPolynomial.funext_iff] at h
  obtain ⟨u,hu⟩ := not_forall.mp h
  rw [map_mul, eval_X, map_zero] at hu
  have hb := left_ne_zero_of_mul hu
  have hg := right_ne_zero_of_mul hu
  let z := WittVector.mk p (fun j => if hj : j < 22 then u (oldZ j hj) else 0)
  have hz (j : ℕ) (hj : j < 22) : z.coeff j = u (oldZ j hj) := by
    simp [z, hj]
  have hz0 : z.coeff 0 = u zBase := hz 0 (by decide)
  let r : XY → K := fun v => u (oldX v.1.1) / u zBase
  refine ⟨z, hz0 ▸ hb, ?_⟩
  have e : ((eval r).comp (dehom z).toRingHom) G = eval u G := by
    refine hom_congr_vars ?_ ?_ rfl
    · ext c
      simp [dehom, ev]
    · intro v hv _
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, eval_X]
      rcases remaining_cases v (mem_supported.mp hs hv) with ⟨i,rfl⟩ | ⟨j,hj,rfl⟩
      · rw [dehom_X0, map_mul, eval_C, eval_X, hz0]
        exact mul_div_cancel₀ _ hb
      · rw [dehom_Z, eval_C, hz j hj]
  intro h0
  apply hg
  rw [← e, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, h0, map_zero]

end
end Arithmetic.WittCoordinateVanishing.Buchi06
