import SecondPrime
import FirstSupport
import FirstHomogeneous

open Polynomial
namespace Buchi.S9
noncomputable section
variable {k : Type} [Field k]

/-- The only homogeneous factors lost in the affine chart are scalar multiples
    of a power of z. They are units if the original lift has no factor z. -/
private theorem first_cone_prime {p m : ℕ} {H : BoxSlots k 21}
    (h : MvPolynomial.IsWeightedHomogeneous (hWeight p) H m)
    (hp : Prime (flattenPair k 21 H)) (hz : ¬ MvPolynomial.X none ∣ H) :
    Prime H := by
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  refine ⟨fun hu => hp.not_isUnit (hu.map _),?_⟩
  intro A B hAB
  have factor {T : BoxSlots k 21} (ht : T ∣ H) (hu : IsUnit (flattenPair k 21 T)) :
      IsUnit T := by
    have hn : H ≠ 0 := fun h0 => hz (h0.symm ▸ dvd_zero _)
    have hzt : ¬ MvPolynomial.X none ∣ T := fun hd => hz (hd.trans ht)
    obtain ⟨V,hv⟩ := ht
    rw [hv] at hn h
    obtain ⟨a,ha⟩ := weighted_factor hn h
    obtain ⟨r,hr,he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (hu.map (unpackPair k 21))
    have hx : MvPolynomial.IsWeightedHomogeneous (hWeight p)
        (MvPolynomial.X none : BoxSlots k 21) 1 :=
      MvPolynomial.isWeightedHomogeneous_X k (hWeight p) none
    have hpow : MvPolynomial.IsWeightedHomogeneous (hWeight p)
        (MvPolynomial.C r * (MvPolynomial.X none : BoxSlots k 21) ^ a) a := by
      simpa using (hx.pow a).C_mul r
    have ht' : T = MvPolynomial.C r * MvPolynomial.X none ^ a := by
      apply Iterated.flatten_injective ha hpow
      rw [map_mul, map_pow, show flattenPair k 21 (MvPolynomial.X none) = 1 by
        simp [flattenPair], one_pow, mul_one, ← he, flatten_unpack_first]
    rw [ht'] at hzt ⊢
    cases a with
    | zero => simpa using hr.map (MvPolynomial.C : k →+* BoxSlots k 21)
    | succ n => exact (hzt (dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) _)).elim
  have hmul := congrArg (flattenPair k 21) hAB
  rw [map_mul] at hmul
  exact (hp.irreducible.isUnit_or_isUnit hmul).imp
    (factor ⟨B,hAB⟩) (factor ⟨A,hAB.trans (mul_comm _ _)⟩)

/-- Choose a homogeneous representative of least weight. Any extra factor
    z could be removed without changing the plane equation. -/
theorem first_cone (p : ℕ) (F : k[X][X]) (hf : Prime F) (d : ℕ)
    (df : ∀ i ∈ F.support, (F.coeff i).natDegree + i ≤ d) :
    ∃ m ≤ d, ∃ H : BoxSlots k 21, Prime H ∧
      MvPolynomial.IsWeightedHomogeneous (hWeight p) H m ∧
      flattenPair k 21 H = MvPolynomial.C (F.map MvPolynomial.C) ∧
      H ∈ MvPolynomial.supported k (retained 21) ∧ ¬ MvPolynomial.X none ∣ H := by
  classical
  let G : PairSlots k 21 := MvPolynomial.C (F.map MvPolynomial.C)
  let lift (n : ℕ) := ∃ H : BoxSlots k 21,
    MvPolynomial.IsWeightedHomogeneous (hWeight p) H n ∧ flattenPair k 21 H = G
  have hd : lift d := first_homogeneous p G d (plane_degree 21 p F d df)
  have hex : ∃ n, lift n := ⟨d,hd⟩
  obtain ⟨H,hH,he⟩ := Nat.find_spec hex
  have hp : Prime (flattenPair k 21 H) := by
    rw [he]
    exact (MvPolynomial.prime_C_iff (Fin 21)).mpr (prime_free 21 F hf)
  have hz : ¬ MvPolynomial.X none ∣ H := by
    rintro ⟨T,hT⟩
    rw [mul_comm] at hT
    have hn : H ≠ 0 := fun h0 => hp.ne_zero (by rw [h0,map_zero])
    rw [hT] at hn hH he
    obtain ⟨a,ha⟩ := weighted_factor hn hH
    have hx : MvPolynomial.IsWeightedHomogeneous (hWeight p)
        (MvPolynomial.X none : BoxSlots k 21) 1 :=
      MvPolynomial.isWeightedHomogeneous_X k (hWeight p) none
    have hm := hH.inj_right hn (ha.mul hx)
    rw [map_mul, show flattenPair k 21 (MvPolynomial.X none) = 1 by simp [flattenPair],
      mul_one] at he
    exact Nat.find_min hex (show a < Nat.find hex by omega) ⟨T,ha,he⟩
  exact ⟨_,Nat.find_min' hex hd,H,first_cone_prime hH hp hz,hH,he,
    first_supported p _ H _ hH he,hz⟩

#print axioms first_cone

end
end Buchi.S9
