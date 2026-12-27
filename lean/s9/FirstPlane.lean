import DoubleWitt
open Polynomial
namespace Buchi.S9
noncomputable section

variable {k : Type} [Field k] (m p : ℕ)

private theorem prime_slot_C {A : Type} [CommRing A] [IsDomain A]
    (F : A) (hf : Prime F) : Prime (MvPolynomial.C F : MvPolynomial (Fin m) A) := by
  let I := Ideal.span {F}
  let q := Ideal.Quotient.mk I
  let φ : MvPolynomial (Fin m) A →+* MvPolynomial (Fin m) (A ⧸ I) := MvPolynomial.map q
  have hI : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hf
  have hq (u : A) : q u = 0 ↔ F ∣ u := Ideal.Quotient.eq_zero_iff_dvd _ _
  have he (g : MvPolynomial (Fin m) A) : MvPolynomial.C F ∣ g ↔ φ g = 0 :=
    MvPolynomial.C_dvd_iff_map_hom_eq_zero q F hq g
  refine ⟨(map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr hf.ne_zero,?_,?_⟩
  · intro h
    have hu := h.map φ
    rw [(he _).mp (dvd_refl _)] at hu
    exact not_isUnit_zero hu
  · intro a b h
    rw [he, map_mul, mul_eq_zero, ← he, ← he] at h
    exact h

private theorem prime_retract {A B : Type} [CommRing A] [CommRing B]
    (ι : A →+* B) (π : B →+* A) (hπι : ∀ a, π (ι a) = a)
    (u : A) (h : Prime (ι u)) : Prime u := by
  refine ⟨fun he => h.ne_zero (by rw [he,map_zero]), fun hu => h.not_isUnit (hu.map ι),?_⟩
  intro a b hab
  have hm := map_dvd ι hab
  rw [map_mul] at hm
  have hd (t : A) (ht : ι u ∣ ι t) : u ∣ t := by
    simpa only [hπι] using map_dvd π ht
  exact (h.dvd_or_dvd hm).imp (hd a) (hd b)

/-- Adding free first-vector slots Z preserves primality of the plane curve. -/
theorem prime_free (F : k[X][X]) (hf : Prime F) :
    Prime (F.map (MvPolynomial.C : k[X] →+* Slots k m)) := by
  have hout : slotsOut (F.map MvPolynomial.C) = (MvPolynomial.C F :
      MvPolynomial (Fin m) k[X][X]) := by
    rw [slotsOut, coe_eval₂RingHom, eval₂_map, MvPolynomial.map_comp_C,
      ← eval₂_map,eval₂_at_apply,← eval₂_eq_eval_map,eval₂_C_X]
  exact prime_retract slotsOut slotsIn slotsIn_out _ (hout.symm ▸ prime_slot_C m F hf)

private theorem scale_degree {A S : Type} [CommRing A] [CommRing S]
    (τ : A[X] →+* S[X]) (hx : (τ X).natDegree ≤ 1)
    (f : A[X]) (d : ℕ) (hc : ∀ i ∈ f.support, (τ (C (f.coeff i))).natDegree + i ≤ d) :
    (τ f).natDegree ≤ d := by
  rw [f.as_sum_support_C_mul_X_pow,map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [map_mul,map_pow]
  have hp : (τ X ^ i).natDegree ≤ i := by simpa using natDegree_pow_le_of_le i hx
  exact natDegree_mul_le.trans ((Nat.add_le_add le_rfl hp).trans (hc i hi))

/-- Plain total degree on F is sufficient for the nested raw grading. -/
theorem plane_degree (F : k[X][X]) (d : ℕ)
    (hF : ∀ i ∈ F.support, (F.coeff i).natDegree + i ≤ d) :
    (pairScale k m p (MvPolynomial.C (F.map MvPolynomial.C))).natDegree ≤ d := by
  let τ := ((pairScale k m p).comp MvPolynomial.C).comp (mapRingHom MvPolynomial.C)
  have hx : (τ X).natDegree ≤ 1 := by
    simp [τ,pairScale,rawScale]
  have hy : (τ (C X)).natDegree ≤ 1 := by
    simp [τ,pairScale,rawScale]
  apply scale_degree τ hx
  intro i hi
  apply le_trans _ (hF i hi)
  apply Nat.add_le_add_right
  apply scale_degree (τ.comp C) hy
  intro j hj
  simpa [τ,pairScale,rawScale] using le_natDegree_of_ne_zero (mem_support_iff.mp hj)

#print axioms prime_free
#print axioms plane_degree
end
end Buchi.S9
