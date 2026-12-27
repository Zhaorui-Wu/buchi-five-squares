import ProjectComponent
open MvPolynomial
namespace Buchi.S2
noncomputable section
local notation "Plane" => MvPolynomial (Fin 2) ℤ

private theorem univariateDegree (p : Polynomial ℤ) {i j : Fin 2} (hij : i ≠ j) :
    degreeOf i (Polynomial.aeval (X j : Plane) p) = 0 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply Nat.eq_zero_of_le_zero
  apply (degreeOf_sum_le _ _ _).trans
  refine Finset.sup_le fun t _ => ?_
  rw [Algebra.smul_def]
  change degreeOf i (C (p.coeff t) * X j ^ t) ≤ 0
  apply (degreeOf_C_mul_le _ _ _).trans
  rw [degreeOf_X_pow_of_ne t hij]

private theorem otherTranscendental {F : Plane} {i j : Fin 2}
    (hi : F.degreeOf i ≠ 0) (hij : i ≠ j) :
    Transcendental ℤ (Ideal.Quotient.mkₐ ℤ (Ideal.span ({F} : Set Plane)) (X j)) := by
  apply transcendental_iff.mpr
  intro p hp
  rw [Polynomial.aeval_algHom_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hp
  by_contra h
  have hn : Polynomial.aeval (X j : Plane) p ≠ 0 :=
    fun hz => h (transcendental_iff.mp (MvPolynomial.transcendental_X ℤ j) p hz)
  obtain ⟨Q,hQ⟩ := hp
  have hq := right_ne_zero_of_mul (hQ ▸ hn : F * Q ≠ 0)
  have ht := univariateDegree p hij
  rw [hQ,degreeOf_mul_eq (ne_zero_of_degreeOf_ne_zero hi) hq] at ht
  omega

/-- The quotient by one factor through the specified integral point. In
the two alternatives, the complementary coordinate occurs in the defining
relation with positive degree. The kernel identifies the whole relation
ideal of the generic point, not just a single vanishing equation. -/
theorem projectBaseComponent {A : Plane} {x y : ℤ} (hne : A ≠ 0)
    (hz : eval ![x,y] A = 0) :
    ∃ F : Plane, Irreducible F ∧ F ∣ A ∧ eval ![x,y] F = 0 ∧ F.totalDegree ≤ A.totalDegree ∧
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (ε : R →+* ℤ) (u v : R),
      ε u = x ∧ ε v = y ∧ (∀ P : Plane, aeval ![u,v] P = 0 ↔ F ∣ P) ∧
      ((Transcendental ℤ u ∧ 0 < F.degreeOf 1) ∨
       (Transcendental ℤ v ∧ 0 < F.degreeOf 0)) := by
  obtain ⟨F,hF,hd,hz'⟩ := factor_in_kernel (eval ![x,y]) A hne hz
  refine ⟨F,hF,hd,hz',totalDegree_le_of_dvd_of_isDomain hd hne,?_⟩
  let I : Ideal Plane := Ideal.span {F}
  have : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hF.prime
  let π := Ideal.Quotient.mkₐ ℤ I
  let ε : (Plane ⧸ I) →+* ℤ := Ideal.Quotient.lift I (eval ![x,y]) (by
    intro P hP
    obtain ⟨Q,rfl⟩ := Ideal.mem_span_singleton.mp hP
    rw [map_mul,hz',zero_mul])
  refine ⟨Plane ⧸ I,inferInstance,inferInstance,ε,π (X 0),π (X 1),?_,?_,?_,?_⟩
  · change eval ![x,y] (X 0) = x
    rw [eval_X]
    rfl
  · change eval ![x,y] (X 1) = y
    rw [eval_X]
    rfl
  · have he : (aeval ![π (X 0),π (X 1)] : Plane →ₐ[ℤ] Plane ⧸ I) = π := by
      apply algHom_ext
      intro i
      rw [aeval_X]
      fin_cases i <;> rfl
    intro P
    exact (congrArg (fun f : Plane →ₐ[ℤ] Plane ⧸ I => f P = 0) he).to_iff.trans
      (Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton)
  by_cases h₁ : F.degreeOf 1 = 0
  · have h₀ : F.degreeOf 0 ≠ 0 := by
      intro h₀
      have h : F.vars = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i
        rw [mem_vars_iff_degreeOf_ne_zero,not_ne_iff]
        fin_cases i
        · exact h₀
        · exact h₁
      have he := vars_eq_empty_iff_eq_C.mp h
      rw [he,eval_C] at hz'
      exact hF.ne_zero (by rw [he,hz',map_zero])
    exact Or.inr ⟨otherTranscendental h₀ (by decide : (0:Fin 2) ≠ 1),Nat.pos_of_ne_zero h₀⟩
  exact Or.inl ⟨otherTranscendental h₁ (by decide : (1:Fin 2) ≠ 0),Nat.pos_of_ne_zero h₁⟩

theorem projectBaseLift {A : Plane} {x y : ℤ} (hne : A ≠ 0)
    (hz : eval ![x,y] A = 0) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (ε : R →+* ℤ) (u v : R),
      ε u = x ∧ ε v = y ∧ aeval ![u,v] A = 0 ∧
      (Transcendental ℤ u ∨ Transcendental ℤ v) := by
  obtain ⟨F,_,hd,_,_,R,r,d,ε,u,v,hx,hy,hk,ht⟩ := projectBaseComponent hne hz
  exact ⟨R,r,d,ε,u,v,hx,hy,(hk A).mpr hd,ht.imp And.left And.left⟩

#print axioms projectBaseLift
end
end Buchi.S2
