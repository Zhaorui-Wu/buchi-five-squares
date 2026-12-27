import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Ideal.Maps

/-! Residue sections for both determinant contractions of §9.
Only residues actually in the support will be used. -/
open MvPolynomial
namespace Buchi.S9
noncomputable section
variable {σ K : Type*} [Field K] (p a : ℕ) [ExpChar K p] [PerfectRing K p]

private lemma offset_inj {q : ℕ} (hq : 0 < q) (r : σ →₀ ℕ) :
    Function.Injective (fun m : σ →₀ ℕ => q • m + r) := by
  intro m n h
  have h' : q • m = q • n := add_right_cancel h
  ext i
  exact Nat.eq_of_mul_eq_mul_left hq (by simpa using DFunLike.congr_fun h' i)

def sectionQ (r : σ →₀ ℕ) (f : MvPolynomial σ K) : MvPolynomial σ K :=
  .ofCoeff (Finsupp.mapRange (iterateFrobeniusEquiv K p a).symm (map_zero _)
    (Finsupp.comapDomain (fun m : σ →₀ ℕ => (p^a) • m + r)
      (AddMonoidAlgebra.coeff f) (offset_inj (pow_pos (expChar_pos K p) a) r).injOn))

theorem coeff_sectionQ (r : σ →₀ ℕ) (f : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (sectionQ p a r f).coeff m =
    (iterateFrobeniusEquiv K p a).symm (f.coeff ((p^a) • m + r)) := rfl

theorem sectionQ_add (r : σ →₀ ℕ) (f g : MvPolynomial σ K) :
    sectionQ p a r (f+g) = sectionQ p a r f + sectionQ p a r g := by
  ext m
  simp [coeff_sectionQ]

private lemma offset_le {q : ℕ} {r d m : σ →₀ ℕ} (hr : ∀ i, r i < q) :
    q • d ≤ q • m + r ↔ d ≤ m := by
  constructor
  · intro h i
    have hi := h i
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hi
    by_contra! hn
    have hle := Nat.mul_le_mul_left q (show m i + 1 ≤ d i from hn)
    rw [Nat.mul_add, Nat.mul_one] at hle
    exact (not_lt_of_ge (hle.trans hi)) (Nat.add_lt_add_left (hr i) _)
  · intro h i
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact (Nat.mul_le_mul_left q (h i)).trans (Nat.le_add_right ..)

theorem sectionQ_mul (r : σ →₀ ℕ) (hr : ∀ i, r i < p^a) (f g : MvPolynomial σ K) :
    sectionQ p a r (f * g ^ (p^a)) = sectionQ p a r f * g := by
  classical
  induction g using MvPolynomial.induction_on' with
  | add g h hg hh =>
    rw [← iterateFrobenius_def, map_add, iterateFrobenius_def, iterateFrobenius_def,
      mul_add, sectionQ_add, hg, hh, mul_add]
  | monomial d c =>
    ext m
    rw [coeff_sectionQ, monomial_pow, coeff_mul_monomial', coeff_mul_monomial']
    simp only [offset_le hr]
    split_ifs with h
    · have ht : p ^ a • m + r - p ^ a • d = p ^ a • (m-d) + r := by
        apply tsub_eq_of_eq_add_rev
        rw [← add_assoc, ← smul_add, add_tsub_cancel_of_le h]
      rw [ht, map_mul, coeff_sectionQ, ← iterateFrobeniusEquiv_def, RingEquiv.symm_apply_apply]
    · exact map_zero _

theorem sectionQ_mem (r : σ →₀ ℕ) (hr : ∀ i, r i < p^a) (I : Ideal (MvPolynomial σ K))
    {f : MvPolynomial σ K} (hf : f ∈ Ideal.map (iterateFrobenius _ p a) I) :
    sectionQ p a r f ∈ I := by
  suffices ∀ u, sectionQ p a r (u * f) ∈ I by simpa using this 1
  refine Submodule.span_induction (p := fun f _ => ∀ u, sectionQ p a r (u * f) ∈ I)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨g,hg,rfl⟩ u
    rw [iterateFrobenius_def, sectionQ_mul p a r hr]
    exact Ideal.mul_mem_left _ _ hg
  · intro u
    rw [mul_zero, show sectionQ p a r (0 : MvPolynomial σ K) = 0 by
      ext m
      simp [coeff_sectionQ]]
    exact zero_mem _
  · intro f g _ _ hf hg u
    rw [mul_add, sectionQ_add]
    exact add_mem (hf _) (hg _)
  · intro c f _ hf u
    rw [smul_eq_mul, ← mul_assoc]
    exact hf _

private def residue (q : ℕ) (m : σ →₀ ℕ) : σ →₀ ℕ :=
  m.mapRange (· % q) (Nat.zero_mod q)

private lemma residue_lt {q : ℕ} (hq : 0 < q) (m : σ →₀ ℕ) (i : σ) :
    residue q m i < q := Nat.mod_lt _ hq

private lemma residue_offset {q : ℕ} {r : σ →₀ ℕ} (hr : ∀ i, r i < q) (d : σ →₀ ℕ) :
    residue q (q • d + r) = r := by
  ext i
  change (q • d + r) i % q = r i
  rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.add_comm,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hr i)]

private lemma sectionQ_mono (r s : σ →₀ ℕ) (hr : ∀ i, r i < p^a)
    (hs : ∀ i, s i < p^a) [DecidableEq σ] :
    sectionQ p a r (monomial s (1:K)) = if s = r then 1 else 0 := by
  classical
  ext m
  rw [coeff_sectionQ, coeff_monomial]
  have h : s = p ^ a • m + r ↔ s = r ∧ m = 0 := by
    constructor
    · intro h
      have he : s = r := by
        simpa [residue_offset hr, show residue (p^a) s = s by
          simpa using residue_offset hs 0] using congrArg (residue (p^a)) h
      exact ⟨he, offset_inj (pow_pos (expChar_pos K p) a) r (by
        simpa only [smul_zero,zero_add] using h.symm.trans he)⟩
    · rintro ⟨h,rfl⟩
      simpa using h
  by_cases he : s = r
  · simp [he, coeff_one, (expChar_pos K p).ne', eq_comm]
  · simp [h, he]

private lemma sectionQ_ext {f g : MvPolynomial σ K}
    (h : ∀ r : σ →₀ ℕ, (∀ i, r i < p^a) → sectionQ p a r f = sectionQ p a r g) :
    f = g := by
  ext m
  let d := m.mapRange (· / (p^a)) (Nat.zero_div _)
  have he : (p ^ a) • d + residue (p ^ a) m = m := by
    ext i
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact Nat.div_add_mod (m i) (p^a)
  have eq := congrArg (fun u : MvPolynomial σ K => u.coeff d)
    (h _ (residue_lt (pow_pos (expChar_pos K p) a) m))
  simpa only [coeff_sectionQ, he, EmbeddingLike.apply_eq_iff_eq] using eq

private lemma sectionQ_sum {ι : Type*} (r : σ →₀ ℕ) (S : Finset ι)
    (f : ι → MvPolynomial σ K) :
    sectionQ p a r (∑ i ∈ S, f i) = ∑ i ∈ S, sectionQ p a r (f i) := by
  ext d
  simp only [coeff_sectionQ, coeff_sum, map_sum]

/-- A nondivisible section survives; no enumeration of the q^m possible indices. -/
theorem sectionQ_survives {C f : MvPolynomial σ K} (h : ¬ C^(p^a) ∣ f) :
    ∃ r : σ →₀ ℕ, (∀ i, r i < p^a) ∧ ¬ C ∣ sectionQ p a r f := by
  classical
  let S := f.support.image (residue (p^a))
  have hs (s) (h : s ∈ S) : ∀ i, s i < p^a := by
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp h
    exact residue_lt (pow_pos (expChar_pos K p) a) d
  have he : f = ∑ s ∈ S, monomial s 1 * (sectionQ p a s f) ^ (p^a) := by
    apply sectionQ_ext p a
    intro r hr
    rw [sectionQ_sum]
    by_cases hmem : r ∈ S
    · rw [Finset.sum_eq_single_of_mem r hmem]
      · rw [sectionQ_mul p a _ hr, sectionQ_mono p a _ _ hr hr, ite_eq_left rfl, one_mul]
      · intro s hS hn
        rw [sectionQ_mul p a _ hr, sectionQ_mono p a _ _ hr (hs s hS), ite_eq_right hn, zero_mul]
    · rw [Finset.sum_eq_zero (fun s hS => by
        rw [sectionQ_mul p a _ hr, sectionQ_mono p a _ _ hr (hs s hS),
          ite_eq_right (show s ≠ r by rintro rfl; exact hmem hS), zero_mul])]
      ext m
      have hz : f.coeff (p^a • m + r) = 0 := by
        by_contra hn
        exact hmem (Finset.mem_image.mpr ⟨_,mem_support_iff.mpr hn,residue_offset hr m⟩)
      simp [coeff_sectionQ, hz]
  by_contra! hbad
  apply h
  rw [he]
  exact Finset.dvd_sum fun s hS => dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hbad s (hs s hS)) _) _

private lemma sectionQ_support {r : σ →₀ ℕ} {f : MvPolynomial σ K}
    {m : σ →₀ ℕ} (hm : (sectionQ p a r f).coeff m ≠ 0) :
    f.coeff (p ^ a • m + r) ≠ 0 := by
  intro h
  exact hm (by rw [coeff_sectionQ, h, map_zero])

theorem sectionQ_supported {S : Set σ} (r : σ →₀ ℕ) {f : MvPolynomial σ K}
    (hf : f ∈ supported K S) : sectionQ p a r f ∈ supported K S := by
  apply mem_supported.mpr
  intro i hi
  obtain ⟨m,hm,hi⟩ := (mem_vars_iff_mem_support i).mp hi
  apply mem_supported.mp hf
  refine (mem_vars_iff_mem_support i).mpr
    ⟨_,mem_support_iff.mpr (sectionQ_support p a (mem_support_iff.mp hm)),?_⟩
  have hp := expChar_pos K p
  have hi' := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  exact (Nat.add_pos_left (Nat.mul_pos (pow_pos hp _) hi') _).ne'

theorem sectionQ_weight {w : σ → ℕ} {n : ℕ} {f : MvPolynomial σ K}
    (hf : IsWeightedHomogeneous w f n) {r : σ →₀ ℕ} (hn : sectionQ p a r f ≠ 0) :
    ∃ d, IsWeightedHomogeneous w (sectionQ p a r f) d ∧ p^a * d + Finsupp.weight w r = n := by
  have hw (m) (hm : (sectionQ p a r f).coeff m ≠ 0) :
      p^a * Finsupp.weight w m + Finsupp.weight w r = n := by
    simpa only [map_add, map_nsmul, smul_eq_mul] using hf (sectionQ_support p a hm)
  obtain ⟨m,hm⟩ := support_nonempty.mpr hn
  have he := hw m (mem_support_iff.mp hm)
  exact ⟨_,fun d hd => Nat.eq_of_mul_eq_mul_left (pow_pos (expChar_pos K p) a)
    (Nat.add_right_cancel ((hw d hd).trans he.symm)), he⟩

#print axioms sectionQ_survives
#print axioms sectionQ_weight
#print axioms sectionQ_mem


end
end Buchi.S9
