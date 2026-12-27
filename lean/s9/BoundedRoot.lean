import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Reverse

open Polynomial IsLocalRing
namespace Buchi.S9

variable {K : Type*} [Field K] (V : ValuationSubring K)

/-- Linear factors whose roots are all unbounded can be normalized simultaneously:
the product after normalization is integral and reduces to one. -/
private theorem normalizeUnbounded (s : Multiset K) (h : ∀ r ∈ s, r ∉ V) :
    ∃ q : Polynomial V, q.map (residue V) = 1 ∧
      (s.map (fun r => X - C r)).prod =
        C (s.map (fun r => 0 - r)).prod * q.map V.subtype := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @cons r s ih =>
    have hr := h r (Multiset.mem_cons_self _ _)
    have hr0 : r ≠ 0 := by rintro rfl; exact hr (zero_mem V)
    obtain ⟨q,hq,he⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    obtain ⟨ha, hm⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp
      ((V.inv_mem_nonunits_iff).mpr (Or.inr hr))
    let a : V := ⟨r⁻¹,ha⟩
    have hz : residue V a = 0 := (residue_eq_zero_iff _).mpr hm
    have hx : X - C r = C (0 - r) * (1 - C (V.subtype a) * X) := by
      have hone : C r * C (V.subtype a) = (1 : K[X]) := by
        rw [← map_mul, show r * V.subtype a = 1 from mul_inv_cancel₀ hr0, map_one]
      rw [zero_sub, map_neg, neg_mul, mul_sub, mul_one, ← mul_assoc, hone, one_mul, neg_sub]
    refine ⟨(1 - C a * X) * q, by simp [hz,hq], ?_⟩
    simp only [Multiset.map_cons, Multiset.prod_cons, he, hx, map_mul,
      Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, map_C, map_X]
    ac_rfl

/-- A nonconstant reduction has a root in the valuation ring, even if the
leading coefficient vanishes upon reduction or the reduced root is multiple. -/
theorem boundedRoot [IsAlgClosed K] (p : Polynomial V)
    (h : ∀ c, p.map (residue V) ≠ C c) : ∃ z : V, p.eval z = 0 := by
  by_contra! hn
  let f := p.map V.subtype
  have hr : ∀ r ∈ f.roots, r ∉ V := by
    intro r hmem hb
    apply hn ⟨r,hb⟩
    apply V.subtype_injective
    rw [map_zero, ← eval_map_apply]
    exact (mem_roots (ne_zero_of_mem_roots hmem)).mp hmem
  obtain ⟨q,hq,he⟩ := normalizeUnbounded V f.roots hr
  have hs := IsAlgClosed.splits f
  have hp : p = C (p.eval 0) * q := by
    apply Polynomial.map_injective _ V.subtype_injective
    rw [Polynomial.map_mul, map_C, ← eval_map_apply, map_zero]
    change f = C (f.eval 0) * q.map V.subtype
    rw [hs.eval_eq_prod_roots, map_mul, mul_assoc, ← he]
    exact hs.eq_prod_roots
  apply h (residue V (p.eval 0))
  conv_lhs => rw [hp, Polynomial.map_mul, map_C, hq, mul_one]

variable {σ : Type*}

/-- Restrict to a line on which the reductions at 0 and 1 differ. This
works without any hypotheses on the number of variables or residue field. -/
theorem boundedRootOnLine [IsAlgClosed K] (p : MvPolynomial σ V) (x : σ → V)
    (h : residue V (MvPolynomial.eval x p) ≠ residue V (MvPolynomial.eval 0 p)) :
    ∃ z : σ → V, MvPolynomial.eval z p = 0 := by
  let q : Polynomial V := MvPolynomial.eval₂Hom C (fun i => C (x i) * X) p
  have he (a : V) : q.eval a = MvPolynomial.eval (fun i => x i * a) p := by
    change evalRingHom a (MvPolynomial.eval₂Hom _ _ p) = _
    rw [MvPolynomial.map_eval₂Hom]
    have hc : (evalRingHom a).comp C = RingHom.id V := by ext; simp
    simp only [hc, map_mul, coe_evalRingHom, eval_C, eval_X]
    rfl
  have hn : ∀ c, q.map (residue V) ≠ C c := by
    intro c hc
    have hq (a : V) : residue V (q.eval a) = c := by
      rw [← eval_map_apply, hc, eval_C]
    apply h
    simpa [he, Pi.zero_def] using (hq 1).trans (hq 0).symm
  obtain ⟨a,ha⟩ := boundedRoot V q hn
  exact ⟨_, (he a).symm.trans ha⟩

variable {L : Type*} [Field L] [Infinite L]

/-- At a pole t = 1/u, a nonconstant leading coefficient in Z forces a
bounded zero in Z. The input D(t) has coefficients in L[Z], not in a
valuation ring; the embedding L → V ensures its residue is faithful. -/
theorem boundedRootAtPole [IsAlgClosed K] (i : L →+* V)
    (u : V) (hu : u ≠ 0) (hm : u ∈ maximalIdeal V)
    (D : Polynomial (MvPolynomial σ L))
    (h : ∀ c, D.leadingCoeff ≠ MvPolynomial.C c) :
    ∃ z : σ → V, D.eval₂
      (MvPolynomial.eval₂Hom (V.subtype.comp i) (fun j => (z j : K))) (u : K)⁻¹ = 0 := by
  let p : MvPolynomial σ V := D.reverse.eval₂ (MvPolynomial.map i) (MvPolynomial.C u)
  have he (x : σ → V) : MvPolynomial.eval x p =
      D.reverse.eval₂ (MvPolynomial.eval₂Hom i x) u := by
    have hc : (MvPolynomial.eval x).comp (MvPolynomial.map i) =
        MvPolynomial.eval₂Hom i x := by ext <;> simp
    unfold p
    rw [Polynomial.hom_eval₂, hc, MvPolynomial.eval_C]
  have hred (x : σ → L) : residue V (MvPolynomial.eval (i ∘ x) p) =
      ((residue V).comp i) (MvPolynomial.eval x D.leadingCoeff) := by
    rw [he, Polynomial.hom_eval₂, (residue_eq_zero_iff _).mpr hm, eval₂_at_zero,
      coeff_zero_reverse, RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.eval₂_comp]
    rfl
  obtain ⟨x,hx⟩ : ∃ x : σ → L, MvPolynomial.eval x D.leadingCoeff ≠
      MvPolynomial.eval 0 D.leadingCoeff := by
    by_contra! hn
    apply h (MvPolynomial.eval 0 D.leadingCoeff)
    exact MvPolynomial.funext fun x => by rw [MvPolynomial.eval_C, hn x]
  have hne : residue V (MvPolynomial.eval (i ∘ x) p) ≠
      residue V (MvPolynomial.eval 0 p) := by
    have hi : (i ∘ (0 : σ → L)) = 0 := by ext; simp
    rw [hred, ← hi, hred]
    exact ((residue V).comp i).injective.ne hx
  obtain ⟨z,hz⟩ := boundedRootOnLine V p _ hne
  refine ⟨z, ?_⟩
  have hu' : (u : K) ≠ 0 := fun hu0 => hu (Subtype.ext hu0)
  let _ := invertibleOfNonzero (inv_ne_zero hu')
  apply (eval₂_reverse_eq_zero_iff _ _ _).mp
  have hz' := congrArg V.subtype hz
  rw [he, Polynomial.hom_eval₂, MvPolynomial.comp_eval₂Hom, map_zero] at hz'
  rw [invOf_eq_inv, inv_inv]
  exact hz'

/-- Output for either box determinant: excluding singular multiplication
over every bounded point forces a nonzero scalar top coefficient. -/
theorem leadingScalarAtPole [IsAlgClosed K] (i : L →+* V)
    (u : V) (hu : u ≠ 0) (hm : u ∈ maximalIdeal V)
    (D : Polynomial (MvPolynomial σ L))
    (h : ∀ z : σ → V, D.eval₂
      (MvPolynomial.eval₂Hom (V.subtype.comp i) (fun j => (z j : K))) (u : K)⁻¹ ≠ 0) :
    ∃ c : L, c ≠ 0 ∧ D.leadingCoeff = MvPolynomial.C c := by
  have hd : D ≠ 0 := by
    rintro rfl
    exact h 0 (eval₂_zero _ _)
  by_contra! hn
  have hnc (c : L) : D.leadingCoeff ≠ MvPolynomial.C c := by
    by_cases hc : c = 0
    · rw [hc, map_zero]
      exact leadingCoeff_ne_zero.mpr hd
    exact hn c hc
  obtain ⟨z,hz⟩ := boundedRootAtPole V i u hu hm D hnc
  exact h z hz

end Buchi.S9
