import FourProjection

/-! Push an affine polynomial on the normalized four-root chart to the
elliptic equation by summing over the Klein four group.  The output is
universal over all commutative algebras over the coefficient field. -/
namespace Buchi.S2.FourKind
noncomputable section
open Polynomial
variable {K : Type} [Field K] [CharZero K]

private def coordinate (K : Type) [Field K] (u v : ℕ) : K[X] :=
  C ((u:K)⁻¹) * (X + C (v:K))

omit [CharZero K] in
private lemma coordinate_degree (u v i : ℕ) :
    ((coordinate K u v)^i).natDegree ≤ i := by
  have h : (coordinate K u v).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le (by simp) (by simp))
  simpa using natDegree_pow_le_of_le i h

private lemma scale {R : Type} [CommRing R] [Algebra K R] (u : ℕ) (hu : 0 < u) (A : R) :
    algebraMap K R ((u : K)⁻¹) * ((u:R)*A) = A := by
  have he : (u:K) ≠ 0 := by exact_mod_cast hu.ne'
  have h := congrArg (algebraMap K R) (inv_mul_cancel₀ he)
  rw [map_mul,map_one,map_natCast] at h
  rw [← mul_assoc,h,one_mul]

private lemma coordinate_eval {R : Type} [CommRing R] [Algebra K R] (x y : R)
    (u v : ℕ) (hu : 0 < u) (he : (u:R)*y^2 = x + v) :
    aeval x (coordinate K u v) = y^2 := by
  rw [coordinate,map_mul,aeval_C,map_add,aeval_X,aeval_C,map_natCast,← he]
  exact scale u hu _

private def evenPart (r : FourKind) (i j l : ℕ) (z : K) : K[X] :=
  C z * (coordinate K r.k 0 ^ i * coordinate K (r.k+r.c) r.c ^ j *
    coordinate K (r.k+r.e) r.e ^ l)

omit [CharZero K] in
private lemma evenPart_degree (r : FourKind) (i j l : ℕ) (z : K) :
    (evenPart r i j l z).natDegree ≤ i+j+l :=
  (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (coordinate_degree ..) (coordinate_degree ..)))
    (coordinate_degree ..)))

private lemma evenPart_eval (r : FourKind) (i j l : ℕ) (z : K)
    {R : Type} [CommRing R] [Algebra K R] (A B D x : R)
    (hx : x = r.k*A^2) (hB : ((r.k:R)+r.c)*B^2 = x+r.c)
    (hD : ((r.k:R)+r.e)*D^2 = x+r.e) :
    aeval x (evenPart r i j l z) = algebraMap K R z * ((A^2)^i * (B^2)^j * (D^2)^l) := by
  have hk : 0 < r.k := by cases r <;> decide
  simp only [evenPart,map_mul,map_pow,aeval_C]
  rw [coordinate_eval x A r.k 0 hk (by simp [hx]),
      coordinate_eval x B (r.k+r.c) r.c (by omega) (by simpa using hB),
      coordinate_eval x D (r.k+r.e) r.e (by omega) (by simpa using hD)]

private def traceForm (r : FourKind) (n : ℕ) (H : MvPolynomial (Fin 3) K) : Prop :=
  ∃ a b : K[X], a.natDegree ≤ 2*n ∧ (b = 0 ∨ b.natDegree+2 ≤ 2*n) ∧
    ∀ (R : Type) [CommRing R] [Algebra K R] (A B D x y : R),
      x = r.k*A^2 → y = r.ell*A*B*D →
      ((r.k:R)+r.c)*B^2 = x+r.c → ((r.k:R)+r.e)*D^2 = x+r.e →
      4*aeval x a + 4*aeval x b*y =
        MvPolynomial.aeval ![A,B,D] H + MvPolynomial.aeval ![A,-B,-D] H +
        MvPolynomial.aeval ![-A,B,-D] H + MvPolynomial.aeval ![-A,-B,D] H

omit [CharZero K] in
private lemma traceForm.add {r : FourKind} {n : ℕ} {F G : MvPolynomial (Fin 3) K}
    (hf : traceForm r n F) (hg : traceForm r n G) : traceForm r n (F+G) := by
  obtain ⟨a,b,ha,hb,hF⟩ := hf
  obtain ⟨u,v,hu,hv,hG⟩ := hg
  refine ⟨a+u,b+v,natDegree_add_le_of_degree_le ha hu,?_,?_⟩
  · rcases hb with rfl|hb
    · simpa using hv
    rcases hv with rfl|hv
    · simp [hb]
    have hd := natDegree_add_le b v
    right
    omega
  intro R _ _ A B D x y hx hy hB hD
  simp only [map_add]
  linear_combination hF R A B D x y hx hy hB hD + hG R A B D x y hx hy hB hD

omit [CharZero K] in
private lemma mono_apply {R : Type} [CommRing R] [Algebra K R]
    (m : Fin 3 →₀ ℕ) (z : K) (A B D : R) :
    MvPolynomial.aeval ![A,B,D] (MvPolynomial.monomial m z) =
      algebraMap K R z * (A^m 0 * B^m 1 * D^m 2) := by
  rw [MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp

private lemma exponent (i : ℕ) : i = 2*(i/2) ∨ i = 2*(i/2)+1 := by omega

set_option maxHeartbeats 1600000 in
private lemma traceForm.monomial (r : FourKind) (n : ℕ) (m : Fin 3 →₀ ℕ)
    (z : K) (hm : m 0 + m 1 + m 2 ≤ 4*n) : traceForm r n (MvPolynomial.monomial m z) := by
  let i := m 0 / 2
  let j := m 1 / 2
  let l := m 2 / 2
  have e₀ : m 0 = 2*i ∨ m 0 = 2*i+1 := exponent _
  have e₁ : m 1 = 2*j ∨ m 1 = 2*j+1 := exponent _
  have e₂ : m 2 = 2*l ∨ m 2 = 2*l+1 := exponent _
  by_cases he : m 0 = 2*i ∧ m 1 = 2*j ∧ m 2 = 2*l
  · refine ⟨evenPart r i j l z,0,(evenPart_degree ..).trans (by omega),.inl rfl,?_⟩
    intro R _ _ A B D x y hx hy hB hD
    rw [evenPart_eval r i j l z A B D x hx hB hD]
    simp only [map_zero,mono_apply,he.1,he.2.1,he.2.2,pow_mul,neg_sq]
    ring
  by_cases ho : m 0 = 2*i+1 ∧ m 1 = 2*j+1 ∧ m 2 = 2*l+1
  · let b := C ((r.ell:K)⁻¹) * evenPart r i j l z
    have hb : b.natDegree ≤ i+j+l := (natDegree_C_mul_le _ _).trans (evenPart_degree ..)
    refine ⟨0,b,by simp,.inr (by omega),?_⟩
    intro R _ _ A B D x y hx hy hB hD
    unfold b
    rw [map_mul,aeval_C, evenPart_eval r i j l z A B D x hx hB hD,hy]
    have hh : 0 < r.ell := by cases r <;> decide
    simp only [map_zero,mono_apply,ho.1,ho.2.1,ho.2.2,pow_succ,pow_mul]
    linear_combination 4 * scale (K := K) r.ell hh
      (algebraMap K R z * ((A^2)^i * (B^2)^j * (D^2)^l) * A*B*D)
  refine ⟨0,0,by simp,.inl rfl,?_⟩
  intro R _ _ A B D x y hx hy hB hD
  rcases e₀ with h₀|h₀ <;> rcases e₁ with h₁|h₁ <;> rcases e₂ with h₂|h₂
  all_goals first
    | exact (he ⟨h₀,h₁,h₂⟩).elim
    | exact (ho ⟨h₀,h₁,h₂⟩).elim
    | simp only [map_zero,mono_apply,h₀,h₁,h₂,pow_succ,pow_mul]; ring

theorem conjugates (r : FourKind) (n : ℕ) (H : MvPolynomial (Fin 3) K)
    (hH : H.totalDegree ≤ 4*n) :
    ∃ a b : K[X], a.natDegree ≤ 2*n ∧ (b = 0 ∨ b.natDegree+2 ≤ 2*n) ∧
    ∀ (R : Type) [CommRing R] [Algebra K R] (A B D x y : R),
      x = r.k*A^2 → y = r.ell*A*B*D →
      ((r.k:R)+r.c)*B^2 = x+r.c → ((r.k:R)+r.e)*D^2 = x+r.e →
      4*aeval x a + 4*aeval x b*y =
        MvPolynomial.aeval ![A,B,D] H + MvPolynomial.aeval ![A,-B,-D] H +
        MvPolynomial.aeval ![-A,B,-D] H + MvPolynomial.aeval ![-A,-B,D] H := by
  change traceForm r n H
  rw [H.as_sum]
  have h : ∀ s : Finset (Fin 3 →₀ ℕ), s ⊆ H.support →
      traceForm r n (∑ m ∈ s, MvPolynomial.monomial m (H.coeff m)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨0,0,by simp,.inl rfl,?_⟩
      intros
      simp
    | @insert m s hm ih =>
      intro hs
      rw [Finset.sum_insert hm]
      apply traceForm.add _ (ih (Finset.insert_subset_iff.mp hs).2)
      have hd := (MvPolynomial.le_totalDegree (Finset.insert_subset_iff.mp hs).1).trans hH
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_three] at hd
      exact traceForm.monomial r n m _ hd
  exact h _ (Finset.Subset.refl _)

#print axioms conjugates
end
end Buchi.S2.FourKind
