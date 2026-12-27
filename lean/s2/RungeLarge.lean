import WindowMassBasic
import ParameterKernelAdjugate

/-! A binary homogeneous Bézout bound at infinity.  The square matrix
is built before setting the second coordinate to 1; in particular,
no hypothesis about either leading coefficient is needed. -/

namespace Buchi.S2
noncomputable section
open MvPolynomial
namespace BinaryBezout

local notation "R" => MvPolynomial (Fin 2) ℤ
local notation "J" => Fin 2 →₀ ℕ
local notation "φ" => MvPolynomial.map (algebraMap ℤ ℚ) (σ := Fin 2)
variable {n g h : ℕ}

private def shape (i : Fin n) : J :=
  Finsupp.equivFunOnFinite.symm ![i.val, n-1-i.val]

private lemma shape_degree (i : Fin n) : (shape i).degree = n-1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  simp [shape]
  omega

private lemma shape_inj (n : ℕ) : Function.Injective (shape (n:=n)) := by
  intro i j he
  apply Fin.ext
  simpa [shape] using congrArg (fun m : J => m 0) he

private def basic (i : Fin n) : R := monomial (shape i) 1

private lemma homogeneous_basic (i : Fin n) : (basic i).IsHomogeneous (n-1) :=
  isHomogeneous_monomial _ (shape_degree i)

private lemma basis_ext (hn : 0 < n) {F G : R} (hf : F.IsHomogeneous (n-1))
    (hg : G.IsHomogeneous (n-1)) (he : ∀ i : Fin n, F.coeff (shape i) = G.coeff (shape i)) :
    F = G := by
  ext d
  by_cases hd : d.degree = n-1
  · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
    let i : Fin n := ⟨d 0, by omega⟩
    have h : shape i = d := by
      ext a
      fin_cases a <;> simp [shape,i]
      omega
    rw [← h]
    exact he i
  · rw [hf.coeff_eq_zero hd, hg.coeff_eq_zero hd]

private def lin (v : Fin n → ℤ) : R := ∑ i, C (v i) * basic i

private lemma lin_hom (v : Fin n → ℤ) : (lin v).IsHomogeneous (n-1) :=
  IsHomogeneous.sum _ _ _ (fun i _ => (homogeneous_basic i).C_mul _)

private lemma lin_zero (v : Fin n → ℤ) (hv : lin v = 0) (i : Fin n) : v i = 0 := by
  have hc := congrArg (fun P : R => P.coeff (shape i)) hv
  simp only [lin,coeff_sum,coeff_C_mul,basic,coeff_monomial,(shape_inj n).eq_iff] at hc
  simpa using hc

private def rows (G H : R) : Fin h ⊕ Fin g → R :=
  Sum.elim (fun i => basic i * G) (fun i => basic i * H)

private lemma hom_rows {G H : R} (hg : G.IsHomogeneous g) (hh : H.IsHomogeneous h)
    (i : Fin h ⊕ Fin g) : (rows G H i).IsHomogeneous (h+g-1) := by
  cases i with
  | inl i =>
    have := i.isLt
    rw [show h+g-1 = h-1+g by omega]
    exact (homogeneous_basic i).mul hg
  | inr i =>
    have := i.isLt
    rw [show h+g-1 = g-1+h by omega]
    exact (homogeneous_basic i).mul hh

private def mat (G H : R) (g h : ℕ) : Matrix (Fin h ⊕ Fin g) (Fin h ⊕ Fin g) ℤ :=
  Matrix.of fun i j => (rows G H i).coeff (shape (finSumFinEquiv j))

private lemma expansion {G H : R} (hg : G.IsHomogeneous g) (hh : H.IsHomogeneous h)
    (h0 : 0 < h+g) (v : Fin h ⊕ Fin g → ℤ) {F : R} (hf : F.IsHomogeneous (h+g-1))
    (he : ∀ j, (∑ i, v i * mat G H g h i j) = F.coeff (shape (finSumFinEquiv j))) :
    (∑ i, C (v i) * rows G H i) = F := by
  apply basis_ext h0 (IsHomogeneous.sum _ _ _ (fun i _ => (hom_rows hg hh i).C_mul _)) hf
  intro k
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective k
  rw [coeff_sum]
  simp only [coeff_C_mul]
  exact he j

private lemma mat_det {G H : R} (hg : G.IsHomogeneous g) (hh : H.IsHomogeneous h)
    (hg0 : 0 < g) (hgn : G ≠ 0) (hc : IsRelPrime (φ G) (φ H)) :
    (mat G H g h).det ≠ 0 := by
  intro h0
  obtain ⟨v,hv,he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  have hid := expansion hg hh (by omega) v (isHomogeneous_zero _ _ _) (fun j => congrFun he j)
  let U := lin (fun i => v (.inl i))
  let V := lin (fun i => v (.inr i))
  have huv : U * G + V * H = 0 := by
    simpa only [U,V,lin,Finset.sum_mul,mul_assoc,Fintype.sum_sum_type,rows,
      Sum.elim_inl,Sum.elim_inr] using hid
  have hinj : Function.Injective φ :=
    MvPolynomial.map_injective _ (IsFractionRing.injective ℤ ℚ)
  have hd : φ G ∣ φ V := by
    apply hc.dvd_of_dvd_mul_right
    rw [← map_mul,eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans huv),map_neg,map_mul]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  have hV : V = 0 := by
    by_contra hn
    have hvd := totalDegree_le_of_dvd_of_isDomain hd ((map_ne_zero_iff φ hinj).mpr hn)
    rw [(hg.map _).totalDegree ((map_ne_zero_iff φ hinj).mpr hgn)] at hvd
    have hs : g ≤ g-1 := hvd.trans (((lin_hom _).map _).totalDegree_le)
    omega
  have hU : U = 0 := by
    rw [hV,zero_mul,add_zero] at huv
    exact (mul_eq_zero.mp huv).resolve_right hgn
  apply hv
  funext i
  cases i with
  | inl i => exact lin_zero _ hU i
  | inr i => exact lin_zero _ hV i

private lemma bezout {G H : R} (hg : G.IsHomogeneous g) (hh : H.IsHomogeneous h)
    (h0 : 0 < h+g) (j₀ : Fin h ⊕ Fin g) :
    let D := mat G H g h
    (∑ i, C (D.adjugate j₀ i) * rows G H i) =
      C D.det * basic (finSumFinEquiv j₀) := by
  intro D
  apply expansion hg hh h0 _ ((homogeneous_basic _).C_mul _)
  intro j
  change (D.adjugate * D) j₀ j = _
  rw [Matrix.adjugate_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    coeff_C_mul, basic, coeff_monomial]
  simp only [(shape_inj _).eq_iff, Equiv.apply_eq_iff_eq]

private lemma coefficient_bound {G H : R} {A : ℝ} (hmG : coeffMass G ≤ A)
    (hmH : coeffMass H ≤ A) (i j : Fin h ⊕ Fin g) :
    |(mat G H g h i j : ℝ)| ≤ A := by
  let P := rows G H i
  have he (d : J) : |(P.coeff d : ℝ)| ≤ coeffMass P := by
    simpa using coeffMass_on P {d}
  refine (he (shape (finSumFinEquiv j))).trans ?_
  dsimp only [P]
  cases i with
  | inl i =>
    refine (coeffMass_mul (basic i) G).trans ?_
    simpa [basic,coeffMass_monomial] using hmG
  | inr i =>
    refine (coeffMass_mul (basic i) H).trans ?_
    simpa [basic,coeffMass_monomial] using hmH

private lemma basic_eval (i : Fin n) (x z : ℤ) :
    eval ![x,z] (basic i) = x^i.val * z^(n-1-i.val) := by
  rw [basic,eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_two]
  simp [shape]

private lemma basic_le (i : Fin n) {x z : ℤ} (hx : |x| ≤ z) (hz : 0 < z) :
    |(eval ![x,z] (basic i):ℝ)| ≤ (z:ℝ)^(n-1) := by
  rw [basic_eval,Int.cast_mul,Int.cast_pow,Int.cast_pow,abs_mul, abs_pow,abs_pow,
    abs_of_pos (by exact_mod_cast hz : 0 < (z:ℝ))]
  calc
    _ ≤ (z:ℝ)^i.val * (z:ℝ)^(n-1-i.val) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hx) _) (by positivity)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (by omega)]

private lemma rows_le {x z : ℤ} {G H : R} {T : ℝ}
    (hx : |x| ≤ z) (hz : 0 < z)
    (hG : |(eval ![x,z] G:ℝ)| ≤ (z:ℝ)^g / T)
    (hH : |(eval ![x,z] H:ℝ)| ≤ (z:ℝ)^h / T) (i : Fin h ⊕ Fin g) :
    |(eval ![x,z] (rows G H i):ℝ)| ≤ (z:ℝ)^(h+g-1) / T := by
  cases i with
  | inl i =>
    change |(eval ![x,z] (basic i * G):ℝ)| ≤ _
    rw [map_mul, Int.cast_mul, abs_mul]
    refine (mul_le_mul (basic_le i hx hz) hG (abs_nonneg _) (by positivity)).trans ?_
    have := i.isLt
    rw [← mul_div_assoc, ← pow_add, show h-1+g = h+g-1 by omega]
  | inr i =>
    change |(eval ![x,z] (basic i * H):ℝ)| ≤ _
    rw [map_mul, Int.cast_mul, abs_mul]
    refine (mul_le_mul (basic_le i hx hz) hH (abs_nonneg _) (by positivity)).trans ?_
    have := i.isLt
    rw [← mul_div_assoc, ← pow_add, show g-1+h = h+g-1 by omega]

private lemma budget {B : ℕ} {l : ℝ} (hB : 100 ≤ B) (hl : 1 ≤ l) (hn : n ≤ 2*B) :
    (n:ℝ) * ((n:ℝ)*Real.exp ((B:ℝ)^5*l))^n < Real.exp ((B:ℝ)^10*l) := by
  have hb : (100:ℝ) ≤ B := by exact_mod_cast hB
  have hb1 : (1:ℝ) ≤ B := by linarith
  have hn₂ : (n:ℝ) ≤ (B:ℝ)^2 := by
    rw [sq]
    exact le_trans (by exact_mod_cast hn : (n:ℝ) ≤ 2*(B:ℝ))
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hn₅ := hn₂.trans ((pow_le_pow_right₀ hb1 (by decide : 2 ≤ 5)).trans
    (le_mul_of_one_le_right (by positivity) hl))
  have he : (n:ℝ) ≤ Real.exp n :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp n)
  refine lt_of_le_of_lt (mul_le_mul he
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right he
      (Real.exp_pos ((B:ℝ)^5*l)).le) n) (by positivity) (by positivity)) ?_
  rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_exp]
  have hl1 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=5) hb1) hl
  have hb₃ : (3:ℝ) < (B:ℝ)^3 :=
    lt_of_lt_of_le (by linarith : (3:ℝ) < B)
      (by simpa using pow_le_pow_right₀ hb1 (by decide : 1 ≤ 3))
  calc
    _ = (n:ℝ) * (1 + ((n:ℝ) + (B:ℝ)^5*l)) := by ring
    _ ≤ (B:ℝ)^2 * (3 * ((B:ℝ)^5*l)) :=
      mul_le_mul hn₂ (by linarith) (by positivity) (by positivity)
    _ < (B:ℝ)^2 * ((B:ℝ)^3 * ((B:ℝ)^5*l)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hb₃ (by positivity)) (by positivity)
    _ = _ := by ring

private lemma lower {G H : R} {A T : ℝ} {x z : ℤ}
    (hg : G.IsHomogeneous g) (hh : H.IsHomogeneous h)
    (hg0 : 0 < g) (hgn : G ≠ 0) (hc : IsRelPrime (φ G) (φ H))
    (hmG : coeffMass G ≤ A) (hmH : coeffMass H ≤ A) (hA : 1 ≤ A)
    (hx : |x| ≤ z) (hz : 0 < z) (ht : 0 < T)
    (hG : |(eval ![x,z] G:ℝ)| ≤ (z:ℝ)^g / T)
    (hH : |(eval ![x,z] H:ℝ)| ≤ (z:ℝ)^h / T) :
    T ≤ (↑(h+g:ℕ):ℝ) * ((↑(h+g:ℕ):ℝ)*A)^(h+g) := by
  let D := mat G H g h
  let n := h+g
  let k : Fin (h+g) := ⟨0,by omega⟩
  let j₀ : Fin h ⊕ Fin g := finSumFinEquiv.symm k
  let W := (z:ℝ)^(h+g-1)
  let P := ∑ i, C (D.adjugate j₀ i) * rows G H i
  have hd : 1 ≤ |(D.det:ℝ)| := by exact_mod_cast Int.one_le_abs (mat_det hg hh hg0 hgn hc)
  have hlow : W ≤ |(eval ![x,z] P:ℝ)| := by
    have hp : P = C D.det * basic k := by
      simpa only [j₀,Equiv.apply_symm_apply] using bezout hg hh (by omega) j₀
    rw [hp,map_mul,eval_C,basic_eval,Int.cast_mul,abs_mul]
    dsimp only [k]
    rw [pow_zero,one_mul,Nat.sub_zero,Int.cast_pow,
      abs_of_pos (by positivity : 0 < (z:ℝ)^(h+g-1))]
    exact le_mul_of_one_le_left (by positivity) hd
  have hcard : Fintype.card (Fin h ⊕ Fin g) = n := by simp [n]
  have hadj (i) : |(D.adjugate j₀ i:ℝ)| ≤ ((n:ℝ)*A)^n := by
    have := Buchi.S3.Param.parameterKernel_adjugate_le D A hA (coefficient_bound hmG hmH) j₀ i
    rwa [hcard] at this
  have hw : 0 < W := by unfold W; positivity
  have hu : W ≤ (n:ℝ) * (((n:ℝ)*A)^n * (W / T)) := by
    refine hlow.trans ?_
    unfold P
    rw [map_sum, Int.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin h ⊕ Fin g, ((n:ℝ)*A)^n * (W / T) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_mul,eval_C,Int.cast_mul,abs_mul]
        exact mul_le_mul (hadj i) (rows_le hx hz hG hH i) (abs_nonneg _) (by positivity)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul]
  rw [← mul_assoc,← mul_div_assoc, le_div_iff₀ ht,mul_comm W] at hu
  exact le_of_mul_le_mul_right hu hw

end BinaryBezout

open BinaryBezout

theorem runge_large {G H : MvPolynomial (Fin 2) ℤ} {g h B : ℕ} {l : ℝ} {x z : ℤ}
    (hB : 100 ≤ B) (hl : 1 ≤ l) (hg : G.IsHomogeneous g) (hh : H.IsHomogeneous h)
    (hg0 : 0 < g) (_hh0 : 0 < h) (hgb : g ≤ B) (hhb : h ≤ B) (hgn : G ≠ 0) (_hhn : H ≠ 0)
    (hc : IsRelPrime (map (algebraMap ℤ ℚ) G) (map (algebraMap ℤ ℚ) H))
    (hmG : coeffMass G ≤ Real.exp ((B:ℝ)^5*l)) (hmH : coeffMass H ≤ Real.exp ((B:ℝ)^5*l))
    (hx : |x| ≤ z) (hz : 0 < z) :
    (z:ℝ)^g / Real.exp ((B:ℝ)^10*l) ≤ |(eval ![x,z] G:ℝ)| ∨
    (z:ℝ)^h / Real.exp ((B:ℝ)^10*l) ≤ |(eval ![x,z] H:ℝ)| := by
  by_contra! he
  exact (budget hB hl (show h+g ≤ 2*B by omega)).not_ge
    (lower hg hh hg0 hgn hc hmG hmH (Real.one_le_exp (by positivity))
      hx hz (Real.exp_pos _) he.1.le he.2.le)

#print axioms runge_large
end
end Buchi.S2
