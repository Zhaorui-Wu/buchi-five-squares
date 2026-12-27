import FirstNullTranslate
import InverseGap
import ContactMarks

open MvPolynomial Buchi.S6 Buchi.S9
open Arithmetic.WittCoordinateVanishing.Buchi06
namespace Buchi.S7

theorem eta_weight (p : ℕ) (a : XY →₀ ℕ) :
    etaRaw p (a.mapDomain slotEquiv) = Finsupp.weight (Lattice.xWeight p) a := by
  have he (i : XY) : etaWt p (slotEquiv i) = Lattice.xWeight p i := by
    rcases i with ⟨⟨b,j⟩,hj⟩
    fin_cases b <;> rfl
  rw [etaRaw,Finsupp.weight_apply,Finsupp.weight_apply,Finsupp.sum_mapDomain_index]
  · simp only [he]
  · simp
  · simp [add_mul]

/-- The low-contact test at mark zero specializes to divisibility whenever
    each T-slot has the required raw order. The second vector is arbitrary. -/
theorem low_point {k R : Type} [Field k] [CommRing R] {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial XY k} (hf : lowTest k p 0 f = 0) (φ : k →+* R)
    (T S : TruncatedWittVector p 22 R) (z : R)
    (ht : ∀ j : Fin 22, z^(p^j.val) ∣ T.coeff j) :
    z ^ lowOrder p ∣ slotPoint φ T S (MvPolynomial.rename slotEquiv f) := by
  have hw := (lowTest_zero k p 0 f).mp hf
  rw [lowChange_zero,AlgHom.id_apply] at hw
  rw [(rename slotEquiv f).as_sum,map_sum]
  apply Finset.dvd_sum
  intro b hb
  have hl : lowOrder p ≤ etaRaw p b := by
    obtain ⟨a,rfl,ha⟩ := coeff_rename_ne_zero slotEquiv f b (mem_support_iff.mp hb)
    rw [eta_weight]
    exact hw a (mem_support_iff.mpr ha)
  refine (pow_dvd_pow z hl).trans ?_
  rw [slotPoint, eval₂Hom_monomial]
  apply dvd_mul_of_dvd_right
  rw [etaRaw,Finsupp.weight_apply,Finsupp.sum,Finsupp.prod,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro v _
  rw [smul_eq_mul, mul_comm (b v), pow_mul]
  apply pow_dvd_pow_of_dvd
  rcases v with ⟨i,j⟩
  cases i
  · exact ht j
  · simp [etaWt]

#print axioms low_point
end Buchi.S7
