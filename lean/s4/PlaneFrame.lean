import Mathlib

open MvPolynomial
namespace Buchi.S4
noncomputable section
local notation "Poly" => MvPolynomial (Fin 2) ℤ

/-- Change coordinates from (x,z) to (x,ξ) with ξ=z+t*x. -/
def planeFrame (t : ℕ) (F : Poly) : Poly := bind₁ ![X 0, X 1 - (t : Poly)*X 0] F

theorem planeFrame_aeval (t : ℕ) (F : Poly) {K : Type*} [CommRing K] (x z : K) :
    aeval ![x,z+(t:K)*x] (planeFrame t F) = aeval ![x,z] F := by
  have he : (fun i : Fin 2 => aeval ![x,z+(t:K)*x] (![X 0, X 1 - (t : Poly)*X 0] i)) =
      ![x,z] := by
    funext i
    fin_cases i <;> simp
  rw [planeFrame,aeval_bind₁,he]

theorem planeFrame_irreducible (t : ℕ) (F : Poly) {K : Type*} [Field K]
    (hi : Irreducible (MvPolynomial.map (algebraMap ℤ K) F)) :
    Irreducible (MvPolynomial.map (algebraMap ℤ K) (planeFrame t F)) := by
  let f : Fin 2 → MvPolynomial (Fin 2) K := ![X 0,X 1 - (t : MvPolynomial (Fin 2) K)*X 0]
  let g : Fin 2 → MvPolynomial (Fin 2) K := ![X 0,X 1 + (t : MvPolynomial (Fin 2) K)*X 0]
  have h : (fun i => MvPolynomial.map (algebraMap ℤ K)
      (![X 0, X 1 - (t : Poly)*X 0] i)) = f := by
    funext i
    fin_cases i <;> simp [f]
  have hfg : (fun i => bind₁ g (f i)) = X := by
    funext i
    fin_cases i <;> simp [f,g]
  have hgf : (fun i => bind₁ f (g i)) = X := by
    funext i
    fin_cases i <;> simp [f,g]
  let e := AlgEquiv.ofAlgHom (bind₁ f) (bind₁ g)
    (by ext i : 1; simpa using congrFun hgf i)
    (by ext i : 1; simpa using congrFun hfg i)
  rw [planeFrame,map_bind₁,h]
  exact hi.map e.toRingEquiv

private theorem frame_degree (t : ℕ) (i : Fin 2) :
    (![X 0, X 1 - (t : Poly)*X 0] i).totalDegree ≤ 1 := by
  fin_cases i
  · exact (totalDegree_X _).le
  · refine (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [show (t : Poly) = C (t : ℤ) by simp,totalDegree_C,zero_add,totalDegree_X]

theorem planeFrame_degree_le (t : ℕ) (F : Poly) :
    (planeFrame t F).totalDegree ≤ F.totalDegree := by
  unfold planeFrame
  conv_lhs => rw [F.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hd))
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (frame_degree t i)).trans
    (Nat.mul_one _).le)

private def direction (F : Poly) : Polynomial ℤ :=
  ∑ d ∈ F.support with d 0 + d 1 = F.totalDegree, Polynomial.monomial (d 1) (F.coeff d)

private theorem direction_degree (F : Poly) : (direction F).natDegree ≤ F.totalDegree := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  refine (Polynomial.natDegree_monomial_le _).trans ?_
  exact degreeOf_le_iff.mp (degreeOf_le_totalDegree F 1) d (Finset.mem_filter.mp hd).1

private theorem direction_ne (F : Poly) (hf : F ≠ 0) : direction F ≠ 0 := by
  obtain ⟨d,hd,h⟩ := Finset.exists_mem_eq_sup F.support (support_nonempty.mpr hf)
    (fun d => d.sum fun _ n => n)
  have hh : F.totalDegree = d 0 + d 1 := by
    change F.totalDegree = d.sum (fun _ n => n) at h
    rw [Finsupp.sum_fintype _ _ (by intros; rfl),Fin.sum_univ_two] at h
    exact h
  suffices hh' : (direction F).coeff (d 1) = F.coeff d by
    intro he
    rw [he,Polynomial.coeff_zero] at hh'
    exact (mem_support_iff.mp hd) hh'.symm
  rw [direction,Polynomial.finsetSum_coeff,Finset.sum_eq_single d]
  · exact Polynomial.coeff_monomial_same _ _
  · intro c hc hne
    apply Polynomial.coeff_monomial_of_ne
    intro he
    have hcc := (Finset.mem_filter.mp hc).2
    have he0 : c 0 = d 0 := by omega
    apply hne
    ext i
    fin_cases i
    · exact he0
    · exact he.symm
  · exact fun he => (he (Finset.mem_filter.mpr ⟨hd,hh.symm⟩)).elim

private def line (s : ℤ) (F : Poly) : Polynomial ℤ :=
  aeval ![Polynomial.X,Polynomial.C s * Polynomial.X] F

private theorem line_coeff (s : ℤ) (F : Poly) (a : ℕ) :
    (line s F).coeff a =
      ∑ d ∈ F.support with d 0 + d 1 = a, F.coeff d * s ^ d 1 := by
  unfold line
  conv_lhs => rw [F.as_sum,map_sum]
  rw [Polynomial.finsetSum_coeff,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  rw [aeval_monomial,Finsupp.prod_pow,Fin.prod_univ_two]
  change (Polynomial.C (F.coeff d) *
    (Polynomial.X^d 0 * (Polynomial.C s * Polynomial.X)^d 1)).coeff a = _
  have he : Polynomial.C (F.coeff d) *
      (Polynomial.X^d 0 * (Polynomial.C s * Polynomial.X)^d 1) =
      Polynomial.monomial (d 0 + d 1) (F.coeff d * s ^ d 1) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,pow_add,mul_pow]
    ring
  rw [he,Polynomial.coeff_monomial]

private theorem line_top (t : ℕ) (F : Poly) :
    (line 0 (planeFrame t F)).coeff F.totalDegree = (direction F).eval (-(t:ℤ)) := by
  have he : line 0 (planeFrame t F) = line (-(t:ℤ)) F := by
    have ht : (fun i : Fin 2 => aeval ![Polynomial.X, Polynomial.C (0:ℤ)*Polynomial.X]
        (![X 0,X 1 - (t:Poly)*X 0] i)) =
        ![Polynomial.X,Polynomial.C (-(t:ℤ))*Polynomial.X] := by
      funext i
      fin_cases i <;> simp [neg_mul]
    rw [line,planeFrame,aeval_bind₁,ht,line]
  rw [he,line_coeff,direction,Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Polynomial.eval_monomial]

private theorem frame_top (t : ℕ) (F : Poly) (hn : (direction F).eval (-(t:ℤ)) ≠ 0) :
    (planeFrame t F).degreeOf 0 = F.totalDegree ∧
    (planeFrame t F).totalDegree = F.totalDegree := by
  have h₁ := degreeOf_le_totalDegree (planeFrame t F) 0
  have h₂ := planeFrame_degree_le t F
  suffices h₃ : F.totalDegree ≤ (planeFrame t F).degreeOf 0 by omega
  by_contra! h
  apply hn
  rw [← line_top,line_coeff]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨hd,ht⟩ := Finset.mem_filter.mp hd
  have h0 : d 0 ≤ (planeFrame t F).degreeOf 0 := degreeOf_le_iff.mp le_rfl d hd
  rw [zero_pow (by omega : d 1 ≠ 0),mul_zero]

/-- Among a+2 integer shears, at least two work for the leading form;
one may exclude one more direction, e.g. the tangent at a smooth point. -/
theorem planeFrame_choice (F : Poly) (hf : F ≠ 0)
    (bad : ℕ → Prop) (hb : ∀ i j, bad i → bad j → i = j) :
    ∃ t : ℕ, t ≤ F.totalDegree+1 ∧ ¬bad t ∧ (planeFrame t F).degreeOf 0 = F.totalDegree ∧
      (planeFrame t F).totalDegree = F.totalDegree := by
  classical
  let s := Finset.range (F.totalDegree + 2)
  let u := s.filter fun i => ¬bad i
  have hbad : (s.filter bad).card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
    hb i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hcard : (s.filter bad).card + u.card = F.totalDegree + 2 :=
    (Finset.card_filter_add_card_filter_not (s := s) bad).trans (Finset.card_range _)
  by_contra hnone
  have hinj : u.card ≤ (direction F).roots.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun i : ℕ => -(i:ℤ)) ?_ ?_
    · intro i hi
      obtain ⟨him,hb'⟩ := Finset.mem_filter.mp hi
      have hi' : i < F.totalDegree+2 := Finset.mem_range.mp him
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots (direction_ne F hf)).mpr
      by_contra h
      exact hnone ⟨i,by omega,hb',frame_top i F h⟩
    · intro i _ j _ he
      simpa using he
  have hur : u.card ≤ F.totalDegree := hinj.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (direction_degree F)))
  omega

#print axioms planeFrame_choice
#print axioms planeFrame_irreducible

end
end Buchi.S4
