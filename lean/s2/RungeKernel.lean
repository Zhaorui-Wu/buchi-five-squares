import WindowMassBasic
import ParameterKernel

/-! Replacing a rational Runge witness by a bounded integral witness.
Only monomials in its two supports are used as columns. Rows range over
all high monomials, so no degree hypothesis on the input forms is needed. -/
namespace Buchi.S2
noncomputable section
open MvPolynomial Matrix
local notation "ZI" => MvPolynomial (Fin 2) ℤ
local notation "QR" => MvPolynomial (Fin 2) ℚ
local notation "mon" => Fin 2 →₀ ℕ
local notation "liftQ" => MvPolynomial.map (algebraMap ℤ ℚ)

namespace RungeKer

def synth {R : Type} [CommRing R] (s : Finset (mon)) (x : ↥s → R) :
    MvPolynomial (Fin 2) R :=
  ∑ j : ↥s, monomial j.val (x j)

theorem back (P : QR) : synth P.support (fun j => P.coeff j.val) = P := by
  rw [synth, Finset.sum_coe_sort P.support (fun j => monomial j (P.coeff j))]
  exact P.as_sum.symm

theorem synth_deg (P : QR) (x : ↥P.support → ℤ) :
    (synth P.support x).totalDegree ≤ P.totalDegree := by
  apply totalDegree_finsetSum_le
  exact fun i _ => (totalDegree_monomial_le ..).trans (le_totalDegree i.property)

theorem synth_mass (s : Finset (mon)) (x : ↥s → ℤ) {R : ℝ} (hx : ∀ i, |(x i : ℝ)| ≤ R) :
    coeffMass (synth s x) ≤ s.card * R := by
  refine (coeffMass_sum ..).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ)
    (fun (i : ↥s) _ => (coeffMass_monomial i.val (x i)).trans_le (hx i)))

theorem synth_map (s : Finset (mon)) (x : ↥s → ℤ) :
    liftQ (synth s x) = synth s (fun i => (x i : ℚ)) := by
  simp [synth, map_monomial]

abbrev Row (k : ℕ) := {i : (mon) // k ≤ i.sum fun _ x => x}
abbrev Col (s t : Finset (mon)) := ↥s ⊕ ↥t

def equations (s t : Finset (mon)) (k : ℕ) (F P : ZI) : Matrix (Row k) (Col s t) ℤ :=
  Matrix.of fun i => Sum.elim (fun a => (P * monomial a.val 1).coeff i.val)
    (fun b => -(F * monomial b.val 1).coeff i.val)

theorem entry (P : ZI) (e d : (mon)) :
    |((P * monomial d 1).coeff e : ℝ)| ≤ coeffMass P := by
  have h := coeffMass_on (P * monomial d 1) {e}
  simp only [Finset.sum_singleton] at h
  exact h.trans ((coeffMass_mul ..).trans (by simp [coeffMass_monomial]))

theorem scaled (P : ZI) (e d : (mon)) (q : ℚ) :
    ((P * monomial d 1).coeff e : ℚ) * q = (liftQ P * monomial d q).coeff e := by
  have a : monomial d q = C q * monomial d (1 : ℚ) := by simp [C_mul_monomial]
  rw [a,mul_left_comm,coeff_C_mul,mul_comm]
  have hv := coeff_map (algebraMap ℤ ℚ) (P * monomial d 1) e
  rw [map_mul, map_monomial, map_one] at hv
  exact congrArg (fun z : ℚ => q*z) hv.symm

theorem equation_apply (s t : Finset (mon)) (k : ℕ) (F P : ZI)
    (x : Col s t → ℚ) (i : Row k) :
    ((equations s t k F P).map (Int.castRingHom ℚ) *ᵥ x) i =
    (liftQ P * synth s (fun a => x (.inl a)) -
      liftQ F * synth t (fun b => x (.inr b))).coeff i.val := by
  rw [coeff_sub]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, equations, Matrix.map_apply,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Int.coe_castRingHom, Int.cast_neg, neg_mul,
    Finset.sum_neg_distrib, synth, Finset.mul_sum, coeff_sum, scaled, sub_eq_add_neg]

theorem in_kernel (s t : Finset (mon)) (k : ℕ) (F P : ZI) (x : Col s t → ℚ)
    (hk : 0 < k) :
    x ∈ LinearMap.ker ((equations s t k F P).map (Int.castRingHom ℚ)).mulVecLin ↔
      (liftQ P * synth s (fun a => x (.inl a)) -
        liftQ F * synth t (fun b => x (.inr b))).totalDegree < k := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  simp only [equation_apply, Pi.zero_apply]
  constructor
  · intro he
    rw [totalDegree]
    suffices (liftQ P * synth s (fun a => x (.inl a)) -
        liftQ F * synth t (fun b => x (.inr b))).support.sup
          (fun i => i.sum fun _ x => x) ≤ k - 1 by omega
    refine Finset.sup_le fun e h => ?_
    have hn : ¬ k ≤ e.sum fun _ x => x :=
      fun hle => (mem_support_iff.mp h) (he ⟨e,hle⟩)
    exact Nat.le_sub_one_of_lt (lt_of_not_ge hn)
  · intro hd i
    apply notMem_support_iff.mp
    exact fun h => (not_le_of_gt hd) (i.property.trans (le_totalDegree h))

theorem get_column {s t : Finset (mon)} {f : QR} {ι : Type} (g : ι → Col s t → ℚ)
    (x : Col s t → ℚ) (hx : x ∈ Submodule.span ℚ (Set.range g))
    (h : ¬ f ∣ synth s (fun a => x (.inl a))) :
    ∃ i, ¬ f ∣ synth s (fun a => g i (.inl a)) := by
  by_contra! hg
  apply h
  clear h
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact hg i
  | zero => simp [synth]
  | add y z _ _ hy hz =>
    simpa only [synth, Pi.add_apply, map_add, Finset.sum_add_distrib] using dvd_add hy hz
  | smul c y _ hy =>
    simpa only [synth, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, C_mul_monomial]
      using dvd_mul_of_dvd_right hy (C c)

theorem support_size (P : QR) (r : ℕ) (hP : P.totalDegree ≤ r) :
    P.support.card ≤ (r+1)^2 := by
  let s := Finset.range (r+1)
  have he (e : Fin 2 →₀ ℕ) (h : e ∈ P.support) (i : Fin 2) : e i ∈ s :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le
      (degreeOf_le_iff.mp ((degreeOf_le_totalDegree P i).trans hP) e h))
  rw [sq, ← Finset.card_range (r+1), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun e => (e 0, e 1)) ?_ ?_
  · intro e h
    exact Finset.mem_product.mpr ⟨he e h 0,he e h 1⟩
  · intro e _ d _ h
    ext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

theorem col_bound {B m k : ℕ} {A Q : QR} (hB : 100 ≤ B) (hm : m ≤ B^5)
    (hk : k ≤ B^5) (hd : A.totalDegree ≤ m) (hq : Q.totalDegree ≤ m+k) :
    Fintype.card (Col A.support Q.support) ≤ B^11 := by
  have : 0 < B^5 := by positivity
  simp only [Col, Fintype.card_sum, Fintype.card_coe]
  calc
    _ ≤ (m+1)^2+(m+k+1)^2 := Nat.add_le_add (support_size _ _ hd) (support_size _ _ hq)
    _ ≤ (2*B^5)^2+(3*B^5)^2 := by gcongr <;> omega
    _ = 13*B^10 := by ring
    _ ≤ B*B^10 := Nat.mul_le_mul_right _ (by omega)
    _ = B^11 := by ring

theorem cost {B n : ℕ} {l : ℝ} (hB : 100 ≤ B) (hl : 1 ≤ l) (hn : n ≤ B^11) :
    (n:ℝ)*((n:ℝ)*Real.exp ((B:ℝ)^11*l))^n ≤ Real.exp ((B:ℝ)^30*l) := by
  have hn₂ : 1+2*n ≤ B^19 := by
    have : 0 < B^11 := by positivity
    calc
      _ ≤ 3*B^11 := by omega
      _ ≤ B*B^11 := Nat.mul_le_mul_right _ (by omega)
      _ = B^12 := by ring
      _ ≤ B^19 := Nat.pow_le_pow_right (by omega) (by decide)
  have hn' : (n:ℝ) ≤ Real.exp ((B:ℝ)^11*l) := by
    calc
      _ ≤ (B:ℝ)^11 := by exact_mod_cast hn
      _ ≤ (B:ℝ)^11*l := le_mul_of_one_le_right (by positivity) hl
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc
    _ ≤ Real.exp ((B:ℝ)^11*l)*(Real.exp ((B:ℝ)^11*l)*Real.exp ((B:ℝ)^11*l))^n := by gcongr
    _ = Real.exp ((↑(1+2*n):ℝ) * ((B:ℝ)^11*l)) := by
      rw [Real.exp_nat_mul, pow_add, pow_one, pow_mul, pow_two]
    _ ≤ Real.exp ((B:ℝ)^19 * ((B:ℝ)^11*l)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn₂) (by positivity)
    _ = _ := by rw [← mul_assoc, ← pow_add]

end RungeKer
open RungeKer

theorem runge_kernel {B m k r : ℕ} {l : ℝ} {F H : ZI} {A Q : QR}
    (hB : 100 ≤ B) (hl : 1 ≤ l) (hm : m ≤ B^5) (hk : k ≤ B^5) (hr : r ≤ B^5)
    (hF : coeffMass F ≤ Real.exp ((B:ℝ)^5*l)) (hH : coeffMass H ≤ Real.exp ((B:ℝ)^5*l))
    (ha : ¬ liftQ F ∣ A) (hd : A.totalDegree ≤ m) (hq : Q.totalDegree ≤ m+k)
    (he : ((liftQ H)^r*A - liftQ F*Q).totalDegree < k) :
    ∃ U V : ZI, ¬ liftQ F ∣ liftQ U ∧ U.totalDegree ≤ m ∧ V.totalDegree ≤ m+k ∧
      (H^r*U-F*V).totalDegree < k ∧ coeffMass U ≤ Real.exp ((B:ℝ)^30*l) ∧
      coeffMass V ≤ Real.exp ((B:ℝ)^30*l) := by
  classical
  let R := Real.exp ((B:ℝ)^11*l)
  have hR : 1 ≤ R := Real.one_le_exp (by positivity)
  have hf : coeffMass F ≤ R := by
    refine hF.trans (Real.exp_le_exp.mpr ?_)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.pow_le_pow_right (show 0 < B by omega) (show 5 ≤ 11 by decide)
  have hp : coeffMass (H^r) ≤ R := by
    refine (coeffMass_pow H r).trans ((pow_le_pow_left₀ (coeffMass_nonneg H) hH r).trans ?_)
    unfold R
    rw [← Real.exp_nat_mul, Real.exp_le_exp, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hp₁ : r * B^5 ≤ B^11 := by
      exact (Nat.mul_le_mul_right (B^5) hr).trans (by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by decide))
    exact_mod_cast hp₁
  let D := equations A.support Q.support k F (H^r)
  have hD : ∀ i j, |(D i j : ℝ)| ≤ R := by
    intro i j
    cases j with
    | inl a => exact (entry (H^r) i.val a.val).trans hp
    | inr b =>
      change |((-(F * monomial b.val 1).coeff i.val : ℤ) : ℝ)| ≤ R
      rw [Int.cast_neg, abs_neg]
      exact (entry F i.val b.val).trans hf
  obtain ⟨G,hG,_,hspan⟩ := Buchi.S3.Param.parameterKernel D R hR hD rfl
  let x : Col A.support Q.support → ℚ :=
    Sum.elim (fun a => A.coeff a.val) (fun b => Q.coeff b.val)
  have hk₀ : 0 < k := Nat.zero_lt_of_lt he
  have hx : x ∈ Submodule.span ℚ (Set.range (fun i p => (G i p : ℚ))) := by
    rw [hspan]
    apply (in_kernel _ _ _ _ _ _ hk₀).mpr
    simpa only [x, Sum.elim_inl, Sum.elim_inr, back, map_pow] using he
  obtain ⟨i,hi⟩ := get_column (f := liftQ F) _ _ hx
    (by simpa only [x, Sum.elim_inl, back] using ha)
  let U := synth A.support (fun a => G i (.inl a))
  let V := synth Q.support (fun b => G i (.inr b))
  refine ⟨U,V, ?_, (synth_deg A _).trans hd, (synth_deg Q _).trans hq, ?_, ?_, ?_⟩
  · unfold U
    rw [synth_map]
    exact hi
  · have hg : (fun p => (G i p : ℚ)) ∈ LinearMap.ker (D.map (Int.castRingHom ℚ)).mulVecLin := by
      rw [← hspan]
      exact Submodule.subset_span ⟨i,rfl⟩
    have hq' := (in_kernel _ _ _ _ _ _ hk₀).mp hg
    have ht : (liftQ (H^r*U-F*V)).totalDegree < k := by
      unfold U V
      rw [map_sub, map_mul, map_mul, synth_map, synth_map]
      exact hq'
    rw [totalDegree, support_map_of_injective _ (algebraMap ℤ ℚ).injective_int] at ht
    exact ht
  · refine (synth_mass _ _ (fun a => hG i (.inl a))).trans (le_trans ?_
      (cost hB hl (col_bound hB hm hk hd hq)))
    apply mul_le_mul_of_nonneg_right _ (by unfold R; positivity)
    simp [Col]
  · refine (synth_mass _ _ (fun b => hG i (.inr b))).trans (le_trans ?_
      (cost hB hl (col_bound hB hm hk hd hq)))
    apply mul_le_mul_of_nonneg_right _ (by unfold R; positivity)
    simp [Col]

#print axioms runge_kernel
end
end Buchi.S2


