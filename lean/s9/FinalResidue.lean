import BridgeCurve
import TaylorBridge
import BoundedSpan

/-! §9. The final x-residue projection after restoring multiplicity. -/
open Polynomial
namespace Buchi.S9
noncomputable section
variable {k : Type} [Field k]

/-- The coefficient of x^i in the free basis over k[x^P,v], with x^P renamed X. -/
def xResidue (P i : ℕ) (Q : k[X][X]) : k[X][X] :=
  ∑ j ∈ Q.support, monomial j (contract P (divX^[i] (Q.coeff j)))

theorem xResidue_coeff (P i : ℕ) (hP : 0 < P) (Q : k[X][X]) (j n : ℕ) :
    ((xResidue P i Q).coeff j).coeff n = (Q.coeff j).coeff (n*P+i) := by
  rw [xResidue, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hj
  · rw [coeff_contract hP.ne']
    have aux (f : k[X]) (s m : ℕ) : (divX^[s] f).coeff m = f.coeff (m+s) := by
      induction s generalizing m with
      | zero => simp
      | succ s hs =>
        rw [Function.iterate_succ_apply', coeff_divX, hs, show m+1+s = m+(s+1) by omega]
    exact aux _ _ _
  · rw [notMem_support_iff.mp hj, coeff_zero, coeff_zero]

/-- Freeness, before any characteristic assumption. -/
theorem sum_xResidue {P : ℕ} (hP : 0 < P) (Q : k[X][X]) :
    ∑ i ∈ Finset.range P, C (X^i) * curveStar P (xResidue P i Q) = Q := by
  ext j n
  rw [finsetSum_coeff, finsetSum_coeff, Finset.sum_eq_single (n % P)]
  · have hsplit : n = n / P * P + n % P := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
    rw [coeff_C_mul, curveStar, coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coeff_X_pow_mul', ite_eq_left (Nat.mod_le n P), show n - n % P = n / P * P by omega,
      coeff_expand_mul hP, xResidue_coeff P _ hP, ← hsplit]
  · intro i hi hne
    rw [coeff_C_mul, curveStar, coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coeff_X_pow_mul']
    split_ifs with hle
    · rw [coeff_expand hP, ite_eq_right]
      rintro ⟨d,hd⟩
      apply hne
      have he : n = i + P*d := by omega
      rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
    · rfl
  · exact fun h => (h (Finset.mem_range.mpr (Nat.mod_lt n hP))).elim

theorem exists_xResidue {P : ℕ} (hP : 0 < P) (c Q : k[X][X])
    (hq : ¬ curveStar P c ∣ Q) : ∃ i < P, ¬ c ∣ xResidue P i Q := by
  by_contra! h
  apply hq
  rw [← sum_xResidue hP Q]
  apply Finset.dvd_sum
  intro i hi
  obtain ⟨T,hT⟩ := h i (Finset.mem_range.mp hi)
  rw [hT, curveStar, curveStar, Polynomial.map_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- Taking the zeroth residue of a putative quotient descends divisibility. -/
theorem curveStar_not_dvd {P : ℕ} (hp : 0 < P) {c V : k[X][X]} (hv : ¬ c ∣ V) :
    ¬ curveStar P c ∣ curveStar P V := by
  rintro ⟨T,hT⟩
  apply hv
  refine ⟨xResidue P 0 T, ?_⟩
  ext j n
  have he : (curveStar P V).coeff j = (curveStar P c * T).coeff j :=
    congrArg (fun f : k[X][X] => f.coeff j) hT
  rw [curveStar, coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at he
  rw [← coeff_expand_mul hp (V.coeff j) n, he, coeff_mul, coeff_mul,
    finsetSum_coeff, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro b _
  have hzero : (xResidue P 0 T).coeff b.2 = contract P (T.coeff b.2) := by
    ext m
    rw [xResidue_coeff P 0 hp, Nat.add_zero, coeff_contract hp.ne']
  rw [curveStar, coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hzero,
    ← coeff_contract hp.ne', mul_comm (expand k P _), contract_mul_expand hp.ne', mul_comm]

/-- In characteristic p, one top coefficient after multiplication by x^(P-1-i)
extracts exactly the i-th residue. This replaces the triangular inversion. -/
theorem xResidue_hasse (p a i : ℕ) [Fact p.Prime] [CharP k p] (hi : i < p^a)
    (Q : k[X][X]) (j : ℕ) :
    hasseDeriv (p^a-1) (X^(p^a-1-i) * Q.coeff j) =
      (curveStar (p^a) (xResidue (p^a) i Q)).coeff j := by
  have hp : 0 < p^a := by omega
  obtain ⟨G,hG⟩ := residue p a (X^(p^a-1-i) * Q.coeff j)
  rw [hG, curveStar, coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  congr 1
  ext n
  have hu : X ∣ ((X + 1 : k[X])^n - C 1) := by
    rw [X_dvd_iff]
    simp [coeff_X_add_one_pow]
  obtain ⟨A,hA⟩ := hu
  rw [← coeff_expand_mul hp G n, ← hG, hasseDeriv_coeff, ← coeff_X_add_one_pow k,
    pow_add, pow_mul, sub_eq_iff_eq_add'.mp hA, frob_coeff p a _ _ _ _ (by omega),
    coeff_X_add_one_pow, Nat.choose_self, Nat.cast_one, one_pow, one_mul, one_mul,
    xResidue_coeff _ _ hp, show n*p^a+(p^a-1) = n*p^a+i+(p^a-1-i) by omega,
    coeff_X_pow_mul]

/-- Raw weights (1,P) descend to ordinary total degree with the residue
cost i removed before dividing by P. -/
theorem xResidue_degree {P d : ℕ} (hP : 0 < P) (i : ℕ) (Q : k[X][X])
    (hd : ∀ j ∈ Q.support, (Q.coeff j).natDegree + j*P ≤ d) :
    ∀ j ∈ (xResidue P i Q).support,
      ((xResidue P i Q).coeff j).natDegree + j ≤ (d-i) / P := by
  intro j hj
  let f := (xResidue P i Q).coeff j
  have hn : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr (mem_support_iff.mp hj)
  change ((xResidue P i Q).coeff j).coeff f.natDegree ≠ 0 at hn
  rw [xResidue_coeff _ _ hP] at hn
  have hq : Q.coeff j ≠ 0 := fun h => hn (by rw [h, coeff_zero])
  have hbound := hd j (mem_support_iff.mpr hq)
  have hle := le_natDegree_of_ne_zero hn
  change f.natDegree + j ≤ _
  rw [Nat.le_div_iff_mul_le hP, add_mul]
  omega

variable {S : Type} [CommRing S]

/-- One translated coefficient in an ambient ring. Only the action on x
and v matters; the shift may act nontrivially on all auxiliary slots. -/
theorem xResidue_translate (p a i : ℕ) [Fact p.Prime] [CharP k p] (hi : i < p^a)
    (Q : k[X][X]) (ι : k[X][X] →+* S) (τ : S →+* S[X])
    (hx : ∀ f : k[X], τ (ι (C f)) = (yShift f).map (ι.comp C))
    (hv : τ (ι X) = C (ι X)) :
    ((τ (ι (C X)))^(p^a-1-i) * τ (ι Q)).coeff (p^a-1) =
      ι (curveStar (p^a) (xResidue (p^a) i Q)) := by
  let A := curveStar (p^a) (xResidue (p^a) i Q)
  let s := Q.support ∪ A.support
  have hs (F : k[X][X]) (hF : F.support ⊆ s) :
      F = ∑ j ∈ s, C (F.coeff j) * X^j := by
    refine F.as_sum_support_C_mul_X_pow.trans (Finset.sum_subset hF ?_)
    intro j _ hj
    rw [notMem_support_iff.mp hj, map_zero, zero_mul]
  change _ = ι A
  rw [hs Q Finset.subset_union_left, hs A Finset.subset_union_right, map_sum, map_sum,
    Finset.mul_sum, finsetSum_coeff, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, map_pow, map_mul, map_pow, hv, ← map_pow C, ← mul_assoc, coeff_mul_C,
    map_mul ι, map_pow ι, ← map_pow τ, ← map_pow ι, ← map_pow C, ← map_mul τ, ← map_mul ι,
    ← map_mul C, hx, coeff_map, yShift_coeff, xResidue_hasse p a i hi]
  rfl

/-- The one-coefficient projector needs only a single additional derived
order below P, with multiplier degree P-1-i. -/
theorem xResidue_bounded (p a i : ℕ) [Fact p.Prime] [CharP k p] (hi : i < p^a)
    (Q : k[X][X]) (ι : k[X][X] →+* S) (σ τ : S →+* S[X])
    (comm : ∀ f, joint σ (τ f) = (σ f).map τ)
    (hx : ∀ f : k[X], τ (ι (C f)) = (yShift f).map (ι.comp C))
    (hv : τ (ι X) = C (ι X)) (dx : (σ (ι (C X))).natDegree ≤ 1)
    {s : Set S} {d : ℕ} (hQ : ι Q ∈ bounded σ s d) :
    ι (curveStar (p^a) (xResidue (p^a) i Q)) ∈
      bounded σ (derived τ s (p^a-1)) (p^a-1-i+d) := by
  rw [← xResidue_translate p a i hi Q ι τ hx hv, ← map_pow τ]
  refine shift_bounded τ comm s _ _ _ (shift_degree σ τ comm _ _ ?_) hQ
  rw [map_pow]
  simpa using natDegree_pow_le_of_le (p^a-1-i) dx

#print axioms exists_xResidue
#print axioms curveStar_not_dvd
#print axioms xResidue_hasse
#print axioms xResidue_degree
#print axioms xResidue_bounded
end
end Buchi.S9
