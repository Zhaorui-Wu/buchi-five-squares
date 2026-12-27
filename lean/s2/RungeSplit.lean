import ProjectComponent
import ProjectIrredQ
import SecondPrime
import RungeConj

/-! Split a homogeneous binary form at the full multiplicity of one component
at infinity. The two factors are integral and relatively prime over ℚ. -/

open MvPolynomial
open scoped nonZeroDivisors
namespace Buchi.S2
noncomputable section
local notation "Plane" => MvPolynomial (Fin 2) ℤ
local notation "QPlane" => MvPolynomial (Fin 2) ℚ
local notation "toQ" => MvPolynomial.map (σ := Fin 2) (algebraMap ℤ ℚ)
variable {K : Type} [Field K] [Algebra ℚ K]
variable {F P H : Plane} {d : ℕ}

private lemma homogeneous_of_factor (hne : F ≠ 0) (hh : F.IsHomogeneous d)
    (hdiv : P ∣ F) : P.IsHomogeneous P.totalDegree := by
  obtain ⟨T,rfl⟩ := hdiv
  have hinj := IsFractionRing.injective ℤ ℚ
  have hn : toQ (P * T) ≠ 0 :=
    (map_eq_zero_iff _ (MvPolynomial.map_injective _ hinj)).not.mpr hne
  have h := hh.map (algebraMap ℤ ℚ)
  rw [_root_.map_mul] at hn h
  obtain ⟨a,ha⟩ := Buchi.S9.weighted_factor hn h
  have hP : P.IsHomogeneous a := IsHomogeneous.of_map hinj ha
  rwa [hP.totalDegree (left_ne_zero_of_mul hne)]

attribute [local instance] MvPolynomial.algebraMvPolynomial

private lemma relprime_Q_of_omitted (hi : Irreducible P) (hd : 0 < P.totalDegree)
    (hnd : ¬ P ∣ H) : IsRelPrime (toQ P) (toQ H) := by
  apply (project_irred_Q hi hd).isRelPrime_iff_not_dvd.mpr
  intro he
  let M := ℤ⁰.map (MvPolynomial.C (σ := Fin 2))
  have hm : algebraMap Plane QPlane H ∈ (Ideal.span {P}).map (algebraMap Plane QPlane) := by
    rw [Ideal.map_span,Set.image_singleton,MvPolynomial.algebraMap_def,Ideal.mem_span_singleton]
    exact he
  obtain ⟨_,⟨a,ha,rfl⟩,hm⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M QPlane _ _).mp hm
  have hc := (hi.prime.dvd_or_dvd (Ideal.mem_span_singleton.mp hm)).resolve_right hnd
  obtain ⟨b,_,hb⟩ := (dvd_C_iff_exists (nonZeroDivisors.ne_zero ha)).mp hc
  rw [hb,totalDegree_C] at hd
  exact hd.false

private lemma deg_pos_at_zero {a : Fin 2 → K} (hne : F ≠ 0)
    (hz : aeval a F = 0) : 0 < F.totalDegree := by
  by_contra! hn
  have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hn)
  rw [hc,aeval_C] at hz
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hz' := (map_eq_zero_iff _ (algebraMap ℤ K).injective_int).mp hz
  exact hne (by rw [hc,hz',map_zero])

/-- Non-conjugate slopes cannot both belong to the same rational component.
Take its entire prime power, leaving a positive-degree complementary form. -/
theorem runge_split [Normal ℚ K] {u v w r : K} (hne : F ≠ 0) (hh : F.IsHomogeneous d)
    (hv : v ≠ 0) (hr : r ≠ 0) (hp : aeval ![u,v] F = 0) (hq : aeval ![w,r] F = 0)
    (hnc : ¬ ∃ σ : K ≃ₐ[ℚ] K, w/r = σ (u/v)) :
    ∃ G H : Plane, ∃ g h : ℕ, 0 < g ∧ 0 < h ∧ F = G * H ∧
      G.IsHomogeneous g ∧ H.IsHomogeneous h ∧ g + h = d ∧
      IsRelPrime (toQ G) (toQ H) := by
  obtain ⟨P,hi,hdiv,hzero⟩ :=
    factor_in_kernel (aeval ![u,v]).toRingHom F hne hp
  change aeval ![u,v] P = 0 at hzero
  have hP := homogeneous_of_factor hne hh hdiv
  have hd := deg_pos_at_zero hi.ne_zero hzero
  have hm : aeval ![w,r] P ≠ 0 := by
    intro h
    rw [← aeval_map_algebraMap ℚ] at hzero h
    exact hnc (runge_conj (project_irred_Q hi hd) (hP.map _) hv hr hzero h)
  have hfin := hi.prime.finiteMultiplicity_iff_ne_zero.mpr hne
  obtain ⟨H,he,hnd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  let t := multiplicity P F
  have ht : t ≠ 0 := by
    intro hit
    change multiplicity P F = 0 at hit
    rw [hit,pow_zero,one_mul] at he
    exact hnd (he ▸ hdiv)
  have hz : aeval ![w,r] H = 0 := by
    rw [he,map_mul,map_pow] at hq
    exact (mul_eq_zero.mp hq).resolve_left (pow_ne_zero _ hm)
  have hhH := homogeneous_of_factor (P := H) hne hh ⟨P^t,he.trans (mul_comm _ _)⟩
  have hnH : H ≠ 0 := right_ne_zero_of_mul (show P^t * H ≠ 0 from he ▸ hne)
  refine ⟨P^t,H,_,_,Nat.mul_pos hd (Nat.pos_of_ne_zero ht),deg_pos_at_zero hnH hz,
    he,hP.pow t,hhH,?_,?_⟩
  · apply ((hP.pow t).mul hhH).inj_right <;> rwa [← he]
  · rw [_root_.map_pow]
    exact (relprime_Q_of_omitted hi hd hnd).pow_left

#print axioms runge_split
end
end Buchi.S2
