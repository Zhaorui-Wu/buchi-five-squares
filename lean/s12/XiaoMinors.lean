import Mathlib

/-! Three exact minors of the corrected five-column matrix in the audit
of Xiao, Proposition 7.4. Row labels start at zero. -/
namespace Buchi.Xiao
noncomputable section

variable {K : Type} [Field K]

/-- The corrected array in the paper's row convention, with singleton
columns 1, 2, 4, 8, 15. Only the indicated pair labels of `t` are used. -/
def singletonMatrix (b d e f g : K) (t : Fin 16 → K) : Matrix (Fin 10) (Fin 5) K :=
  !![-e*t 14, 2*b*t 13/d, -t 11, 0, 0;
     0, t 13, -2*d*t 11/b, e*t 7, 0;
     0, -f*t 3, 2*d*t 5/b, -t 9, 0;
     0, 0, t 5, -2*b*t 9/d, f*t 14;
     g*t 9, -b*f*t 10, 2*t 12/b, 0, 0;
     0, b*t 10, -6*t 12/(f*b), 0, g*t 7;
     g*t 3, 0, -6*t 6/(e*b), b*t 10, 0;
     0, 0, 2*t 6/b, -b*e*t 10, g*t 13;
     -d*g*t 5, 3*f*t 6/e, 0, -t 12, 0;
     0, t 6, 0, -3*e*t 12/f, d*g*t 11]

def minor (b d e f g : K) (t : Fin 16 → K) (rows : Fin 5 → Fin 10) : K :=
  ((singletonMatrix b d e f g t).submatrix rows id).det

def Aminus (b d f : K) (t : Fin 16 → K) : K :=
  b*d*t 10*t 11 - t 6*t 7 - (3/f)*t 12*t 13

private def tail3 (M : Matrix (Fin 5) (Fin 5) K) (i j k : Fin 5) :=
  M i 2*M j 3*M k 4 - M i 2*M j 4*M k 3 - M i 3*M j 2*M k 4 +
    M i 3*M j 4*M k 2 + M i 4*M j 2*M k 3 - M i 4*M j 3*M k 2

private def tail4 (M : Matrix (Fin 5) (Fin 5) K) (i j k l : Fin 5) :=
  M i 1*tail3 M j k l + -(M j 1*tail3 M i k l) + M k 1*tail3 M i j l + -(M l 1*tail3 M i j k)

private theorem expand (M : Matrix (Fin 5) (Fin 5) K) :
    M.det = M 0 0*tail4 M 1 2 3 4 + -M 1 0*tail4 M 0 2 3 4 +
      M 2 0*tail4 M 0 1 3 4 + -M 3 0*tail4 M 0 1 2 4 + M 4 0*tail4 M 0 1 2 3 := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_five]
  simp only [Matrix.det_succ_column_zero (n := 3), Fin.sum_univ_four,
    Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num
  rfl

variable {b d e f g : K} (t : Fin 16 → K)

theorem minor01579 (hb : b ≠ 0) (hf : f ≠ 0) :
    minor b d e f g t ![0,1,5,7,9] = 2*e^2*g*t 14/b * Aminus b d f t ^ 2 := by
  rw [minor, expand]
  simp [tail4, tail3, singletonMatrix, Aminus]
  field_simp
  ring

theorem minor45679 (hb : b ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) :
    minor b d e f g t ![4,5,6,7,9] =
      -4*g^2*t 10 * (e*t 3*t 12 - t 6*t 9) * Aminus b d f t := by
  rw [minor, expand]
  simp [tail4, tail3, singletonMatrix, Aminus]
  field_simp
  ring

theorem minor03579 (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) :
    minor b d e f g t ![0,3,5,7,9] =
      -e*g*t 14/d * (b*d*e*t 5*t 10 - 4*t 6*t 9) * Aminus b d f t := by
  rw [minor, expand]
  simp [tail4, tail3, singletonMatrix, Aminus]
  field_simp
  ring

/-- For positive rational factor data these nonvanishing hypotheses hold.
The first minor forces Type I. Both other minors then vanish without
imposing any extra equation on their residual factors. -/
theorem minor01579_imp [CharZero K] (hb : b ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hf : f ≠ 0) (hg : g ≠ 0) (h14 : t 14 ≠ 0)
    (h : minor b d e f g t ![0,1,5,7,9] = 0) :
    Aminus b d f t = 0 ∧ minor b d e f g t ![4,5,6,7,9] = 0 ∧
      minor b d e f g t ![0,3,5,7,9] = 0 := by
  rw [minor01579 t hb hf] at h
  have hm : 2*e^2*g*t 14/b ≠ 0 := by simp [he,hg,h14,hb]
  have hz : Aminus b d f t = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hm)
  rw [minor45679 t hb he hf,minor03579 t hb hd hf,hz]
  simp

#print axioms minor01579_imp

end
end Buchi.Xiao
