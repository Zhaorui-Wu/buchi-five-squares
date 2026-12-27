import SingularBudgetDet
import SingularRoot
import SingularF

/-! §2, Runge elimination.  Only the nonvanishing argument uses a
fraction field.  Specialization and the coefficient bound are integral;
in particular neither leading coefficient needs to survive at z. -/

open Polynomial MvPolynomial
namespace Buchi.S2
noncomputable section

local notation "R" => MvPolynomial (Fin 2) ℤ
local notation "T" => MvPolynomial (Fin 1) ℤ
local notation "φ" => MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)

private theorem runge_ne {f g : ℤ[X][X]} (hi : Irreducible f)
    (hd : 0 < f.natDegree) (hnd : ¬ f ∣ g) : f.resultant g ≠ 0 := by
  let K := FractionRing ℤ[X]
  let ψ := algebraMap ℤ[X] K
  have hinj : Function.Injective ψ := IsFractionRing.injective _ _
  have hp := hi.isPrimitive hd.ne'
  have hir : Irreducible (f.map ψ) :=
    hp.irreducible_iff_irreducible_map_fraction_map.mp hi
  have hcop : IsCoprime (f.map ψ) (g.map ψ) :=
    hir.coprime_iff_not_dvd.mpr (fun h =>
      hnd ((hp.dvd_iff_fraction_map_dvd_fraction_map K).mpr h))
  have hr := resultant_ne_zero _ _ hcop
  rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
    resultant_map_map] at hr
  exact fun h => hr ((congrArg ψ h).trans (map_zero _))

private theorem runge_zero {f g : ℤ[X][X]} {x z : ℤ} (hd : 0 < f.natDegree)
    (hf : Polynomial.eval₂ (evalRingHom z) x f = 0)
    (hg : Polynomial.eval₂ (evalRingHom z) x g = 0) :
    Polynomial.eval z (f.resultant g) = 0 := by
  obtain ⟨p,q,_,_,h⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (.inl hd.ne')
  have hm := congrArg (Polynomial.eval₂ (evalRingHom z) x) h
  simpa only [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C,
    hf,hg,zero_mul,zero_add,coe_evalRingHom] using hm.symm

private theorem runge_det {F A : R} {d : ℕ} {H : ℝ} (hf : F.totalDegree ≤ d)
    (ha : A.totalDegree ≤ d) (hfm : coeffMass F ≤ H) (ham : coeffMass A ≤ H) :
    let f := finSuccEquiv ℤ 1 F
    let g := finSuccEquiv ℤ 1 A
    let n := f.natDegree + g.natDegree
    coeffMass (f.resultant g) ≤ (n.factorial:ℝ) * H^n := by
  let f := finSuccEquiv ℤ 1 F
  let g := finSuccEquiv ℤ 1 A
  let N := Polynomial.sylvester f g f.natDegree g.natDegree
  have hH := (coeffMass_nonneg F).trans hfm
  have hh (i j : Fin (f.natDegree + g.natDegree)) :
      (N i j).totalDegree ≤ d ∧ coeffMass (N i j) ≤ H := by
    unfold N Polynomial.sylvester
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · rw [Matrix.of_apply,Fin.addCases_left]
      split
      · exact ⟨(Singular.entry A d ha _).1,(Singular.entry A d ha _).2.trans ham⟩
      · simp [coeffMass,hH]
    · rw [Matrix.of_apply,Fin.addCases_right]
      split
      · exact ⟨(Singular.entry F d hf _).1,(Singular.entry F d hf _).2.trans hfm⟩
      · simp [coeffMass,hH]
  have h := (project_det_cols N (fun _ => d) (fun _ => H) hh).2
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  exact h

private theorem runge_budget {B n : ℕ} {l : ℝ} (hB : 100 ≤ B)
    (hl : 1 ≤ l) (hn : n ≤ 2*B^5) :
    (n.factorial:ℝ) * Real.exp ((B:ℝ)^30*l)^n ≤ Real.exp ((B:ℝ)^45*l) := by
  have hb : (2:ℝ) ≤ B := by exact_mod_cast (by omega : 2 ≤ B)
  have hb1 := (by norm_num : (1:ℝ) ≤ 2).trans hb
  have hn₆ : (n:ℝ) ≤ (B:ℝ)^6 := by
    rw [pow_succ']
    exact le_trans (by exact_mod_cast hn : (n:ℝ) ≤ 2*(B:ℝ)^5)
      (mul_le_mul_of_nonneg_right hb (by positivity))
  have hn₃₀ := hn₆.trans ((pow_le_pow_right₀ hb1 (by decide : 6 ≤ 30)).trans
    (le_mul_of_one_le_right (by positivity) hl))
  have h₉ : (2:ℝ) ≤ (B:ℝ)^9 :=
    hb.trans (by simpa using pow_le_pow_right₀ hb1 (by decide : 1 ≤ 9))
  have hf : (n.factorial:ℝ) ≤ Real.exp (n:ℝ)^n :=
    (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n).trans
      (pow_le_pow_left₀ (by positivity)
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp n)) _)
  refine (mul_le_mul_of_nonneg_right hf (by positivity)).trans ?_
  rw [← mul_pow,← Real.exp_add,← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (B:ℝ)^6 * (2 * ((B:ℝ)^30*l)) :=
      mul_le_mul hn₆ (by rw [two_mul]; exact add_le_add hn₃₀ le_rfl) (by positivity)
        (by positivity)
    _ ≤ (B:ℝ)^6 * ((B:ℝ)^9 * ((B:ℝ)^30*l)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₉ (by positivity)) (by positivity)
    _ = _ := by ring

theorem runge_elim {F A : R} {B : ℕ} {l : ℝ} {x z : ℤ} (hB : 100 ≤ B)
    (hl : 1 ≤ l) (hirr : Irreducible F) (hd : 0 < F.degreeOf 0)
    (hnd : ¬ MvPolynomial.map (algebraMap ℤ ℚ) F ∣ MvPolynomial.map (algebraMap ℤ ℚ) A)
    (hf : F.totalDegree ≤ B^5) (ha : A.totalDegree ≤ B^5)
    (hfm : coeffMass F ≤ Real.exp ((B:ℝ)^30*l))
    (ham : coeffMass A ≤ Real.exp ((B:ℝ)^30*l))
    (hfx : MvPolynomial.eval ![x,z] F = 0) (hax : MvPolynomial.eval ![x,z] A = 0)
    (hz : 0 < z) : (z:ℝ) ≤ Real.exp ((B:ℝ)^45*l) := by
  have hd' : 0 < (singularF F).natDegree := by rwa [singularF_natDegree]
  have hn : ¬ singularF F ∣ singularF A := by
    intro h
    apply hnd
    apply _root_.map_dvd
    simpa only [singularF,RingEquiv.symm_apply_apply] using _root_.map_dvd singularEquiv.symm h
  have hne := runge_ne (hirr.map singularEquiv) hd' hn
  have he := runge_zero hd' ((singularF_eval F x z).trans hfx)
    ((singularF_eval A x z).trans hax)
  have hr := root_trailing_bound hne he hz
  let f := finSuccEquiv ℤ 1 F
  let g := finSuccEquiv ℤ 1 A
  let P := f.resultant g
  have hm : (singularF F).resultant (singularF A) = φ P := by
    rw [singularF_map,singularF_map,natDegree_map_eq_of_injective (φ).injective,
      natDegree_map_eq_of_injective (φ).injective,resultant_map_map]
    rfl
  change z ≤ |((singularF F).resultant (singularF A)).trailingCoeff| at hr
  rw [hm, trailingCoeff, coeff_uniqueAlgEquiv] at hr
  have hk : f.natDegree + g.natDegree ≤ 2*B^5 := by
    dsimp only [f,g]
    rw [natDegree_finSuccEquiv,natDegree_finSuccEquiv,two_mul]
    exact Nat.add_le_add ((degreeOf_le_totalDegree ..).trans hf)
      ((degreeOf_le_totalDegree ..).trans ha)
  have hcoeff (i : Fin 1 →₀ ℕ) : |(P.coeff i:ℝ)| ≤ coeffMass P := by
    simpa only [Finset.sum_singleton] using coeffMass_on P {i}
  refine le_trans ?_ ((hcoeff (Finsupp.single default (φ P).natTrailingDegree)).trans
    ((runge_det hf ha hfm ham).trans (runge_budget hB hl hk)))
  exact_mod_cast hr

#print axioms runge_elim
end
end Buchi.S2
