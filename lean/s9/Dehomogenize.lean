import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing

open MvPolynomial
namespace Buchi.S9

variable {σ K : Type*} [Field K] {w : σ → ℕ} {n c : ℕ}
  {G F : MvPolynomial σ K}

/-- Two evaluations related by a weighted dilation on the variables are
related by the same dilation to the full weight on homogeneous inputs. -/
theorem weightedDilation {R : Type*} [CommRing R]
    (f g : MvPolynomial σ K →+* R) (t : R)
    (hc : ∀ b, f (C b) = g (C b))
    (hx : ∀ i, f (X i) = t ^ w i * g (X i))
    (hG : IsWeightedHomogeneous w G n) :
    f G = t ^ n * g G := by
  induction hG using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add P Q _ _ hp hq => rw [map_add, map_add, hp, hq, mul_add]
  | monomial d b hd =>
    rw [← hd]
    clear hd
    induction d using Finsupp.induction with
    | zero => simp [← C_apply, hc]
    | single_add i k d _ _ ih =>
      rw [monomial_single_add, map_mul, map_pow, hx, mul_pow, ih,
        map_mul, map_pow, map_add, Finsupp.weight_single, smul_eq_mul,
        Nat.mul_comm k, pow_add, pow_mul]
      exact mul_mul_mul_comm _ _ _ _

variable [DecidableEq σ]

/-- Specialize the homogenizing variable to 1, retaining the original
ambient ring so no reindexing of the other variables is needed. -/
noncomputable def dehomAtOne (z : σ) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (Function.update X z 1)

/-- Nondivisibility survives dehomogenization at a unit-weight variable
that does not vanish generically on the prime hypersurface. -/
theorem dehomAtOne_not_dvd (z : σ) (hz : w z = 1)
    (hF : Prime F) (hG : IsWeightedHomogeneous w G n)
    (hc : IsWeightedHomogeneous w F c) (hn : ¬ F ∣ G) (hx : ¬ F ∣ X z) :
    ¬ dehomAtOne z F ∣ dehomAtOne z G := by
  let I := Ideal.span ({F} : Set (MvPolynomial σ K))
  let _ : I.IsPrime := (Ideal.span_singleton_prime hF.ne_zero).mpr hF
  let L := FractionRing (MvPolynomial σ K ⧸ I)
  let g : MvPolynomial σ K →+* L :=
    (algebraMap _ L).comp (Ideal.Quotient.mk I)
  have hg (P : MvPolynomial σ K) : g P = 0 ↔ F ∣ P := by
    rw [show g P = _ from RingHom.comp_apply _ _ P,
      (injective_iff_map_eq_zero' _).mp (IsFractionRing.injective _ L),
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hZ : g (X z) ≠ 0 := mt (hg _).mp hx
  let t := (g (X z))⁻¹
  let φ := eval₂Hom (g.comp C) (fun i => t ^ w i * g (X i))
  let f := φ.comp (dehomAtOne z).toRingHom
  have hf (b : K) : f (C b) = g (C b) := by simp [f,φ,dehomAtOne]
  have hfx (i : σ) : f (X i) = t ^ w i * g (X i) := by
    by_cases hi : i = z
    · subst i
      simp [f,dehomAtOne,hz,t,inv_mul_cancel₀ hZ]
    · simp [f,φ,dehomAtOne,hi]
  intro hd
  have hd' : f F ∣ f G := map_dvd φ hd
  rw [weightedDilation f g t hf hfx hc, weightedDilation f g t hf hfx hG,
    (hg F).mpr (dvd_refl F), mul_zero, zero_dvd_iff] at hd'
  exact hn ((hg G).mp ((mul_eq_zero.mp hd').resolve_left
    (pow_ne_zero n (inv_ne_zero hZ))))

end Buchi.S9
