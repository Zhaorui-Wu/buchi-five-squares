import SingularF
import MordellReturn

/-! Recover the integer coefficients in §4.1 from the projected equation.
The first variable is x, the second is the projection coordinate ξ. -/
open Polynomial Buchi.S2
namespace Buchi.S4.Window.NF
noncomputable section

local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable (P : Plane)

def planeA : ℤ := ((singularF P).coeff (P.degreeOf 0)).coeff 0
def planeQ (i : Fin (P.degreeOf 0)) : ℤ[X] := (singularF P).coeff i.val

theorem planeSliceDegree (i : ℕ) :
    ((singularF P).coeff i).natDegree ≤ P.totalDegree - i := by
  let g := (MvPolynomial.finSuccEquiv ℤ 1 P).coeff i
  rw [singularF_map, coeff_map]
  change (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1) g).natDegree ≤ _
  refine le_trans (b := g.totalDegree) ?_ ?_
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    apply MvPolynomial.notMem_support_iff.mp
    intro hm
    have h := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_single_index (by rfl)] at h
    exact hj.not_ge h
  · by_cases hg : g = 0
    · simp [hg]
    have h : g.totalDegree + i ≤ P.totalDegree :=
      MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P i hg
    omega

theorem planeLeading (htop : P.degreeOf 0 = P.totalDegree) :
    (singularF P).coeff (P.degreeOf 0) = C (planeA P) := by
  apply eq_C_of_natDegree_eq_zero
  exact Nat.eq_zero_of_le_zero ((planeSliceDegree P _).trans (by rw [htop,Nat.sub_self]))

theorem planeA_ne (hp : P ≠ 0) (htop : P.degreeOf 0 = P.totalDegree) : planeA P ≠ 0 := by
  have hn : singularF P ≠ 0 := (map_ne_zero_iff _ singularEquiv.injective).mpr hp
  have h := leadingCoeff_ne_zero.mpr hn
  rw [leadingCoeff, singularF_natDegree, planeLeading P htop] at h
  exact fun e => h (by rw [e,map_zero])

theorem planeQ_degree (htop : P.degreeOf 0 = P.totalDegree) (i : Fin (P.degreeOf 0)) :
    (planeQ P i).natDegree ≤ P.degreeOf 0 - i.val :=
  (planeSliceDegree P i.val).trans_eq (by rw [← htop])

theorem planeSliceHeight {l : ℝ}
    (hc : ∀ m, |(P.coeff m : ℝ)| ≤ Real.exp l) (i j : ℕ) :
    |(((singularF P).coeff i).coeff j : ℝ)| ≤ Real.exp l := by
  rw [singularF_map,coeff_map]
  change |((MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)
    ((MvPolynomial.finSuccEquiv ℤ 1 P).coeff i)).coeff j : ℝ)| ≤ _
  rw [MvPolynomial.coeff_uniqueAlgEquiv,MvPolynomial.finSuccEquiv_coeff_coeff]
  exact hc _

theorem planeCoeffHeight {l : ℝ} (h : coeffLogSup P ≤ l) (m : Fin 2 →₀ ℕ) :
    |(P.coeff m : ℝ)| ≤ Real.exp l := by
  have hh := (coeffHeight_le P m).trans h
  rw [MvPolynomial.coeff_map,algebraMap_int_eq,eq_intCast,integralLogHeight] at hh
  refine le_trans ?_ ((Real.log_le_iff_le_exp (by positivity)).mp hh)
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact Nat.cast_le.mpr (le_max_left _ _)

theorem planeEquation {F : Type} [Field F] (x a : F)
    (htop : P.degreeOf 0 = P.totalDegree) (hr : MvPolynomial.aeval ![x,a] P = 0) :
    (planeA P : F)*x^(P.degreeOf 0) +
      ∑ i : Fin (P.degreeOf 0), Polynomial.aeval a (planeQ P i) * x^i.val = 0 := by
  let f := eval₂RingHom (Polynomial.aeval (R := ℤ) a).toRingHom x
  have he : f.comp singularEquiv.toRingHom =
      (MvPolynomial.aeval ![x,a] : Plane →ₐ[ℤ] F).toRingHom := by
    ext i : 1
    · exact Subsingleton.elim _ _
    · change f (singularF (MvPolynomial.X i)) = MvPolynomial.aeval ![x,a] (MvPolynomial.X i)
      rw [MvPolynomial.aeval_X]
      fin_cases i
      · simp [f,singularF_X_zero]
      · simp [f,singularF_X_one]
  have hz : f (singularF P) = 0 := (DFunLike.congr_fun he P).trans hr
  have heval (c : ℤ[X]) (k : ℕ) : f (C c * X^k) = Polynomial.aeval a c * x^k := by
    simp [f]
  rw [(singularF P).as_sum_range_C_mul_X_pow,singularF_natDegree,
    Finset.sum_range_succ,map_add,map_sum,add_comm] at hz
  simp only [heval] at hz
  rw [planeLeading P htop,aeval_C,algebraMap_int_eq,eq_intCast] at hz
  rw [← Fin.sum_univ_eq_sum_range] at hz
  exact hz

#print axioms planeEquation
#print axioms planeSliceHeight
end
end Buchi.S4.Window.NF
