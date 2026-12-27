import Mathlib
open Polynomial
namespace Buchi.S9
variable {K σ : Type} [Field K]
abbrev PolySlots (σ K : Type) [Field K] := MvPolynomial σ K

/-- Extend a truncated field translation to all positive slots. -/
theorem extendShift (P : ℕ) (hP : 0 < P) (θ : K → K[X])
    (hz : ∀ a, (θ a).coeff 0 = a)
    (ha : ∀ a b, X^P ∣ θ (a+b) - (θ a + θ b))
    (hm : ∀ a b, X^P ∣ θ (a*b) - θ a * θ b)
    (ho : X^P ∣ θ 1 - 1) (hn : X^P ∣ θ 0)
    (Y : σ → (PolySlots σ K)[X]) (hY : ∀ i, (Y i).coeff 0 = MvPolynomial.X i) :
    ∃ T : PolySlots σ K → (PolySlots σ K)[X],
      (∀ f, (T f).coeff 0 = f) ∧
      (∀ f g, X^P ∣ T (f+g) - (T f + T g)) ∧
      (∀ f g, X^P ∣ T (f*g) - T f * T g) ∧
      (∀ a, X^P ∣ T (MvPolynomial.C a) - (θ a).map MvPolynomial.C) ∧
      (∀ i, X^P ∣ T (MvPolynomial.X i) - Y i) := by
  let J : Ideal (PolySlots σ K)[X] := Ideal.span {X^P}
  let π := Ideal.Quotient.mk J
  have eq (a b : (PolySlots σ K)[X]) : π a = π b ↔ X^P ∣ a-b :=
    Ideal.Quotient.eq.trans Ideal.mem_span_singleton
  let ψ := π.comp (Polynomial.mapRingHom (MvPolynomial.C : K →+* PolySlots σ K))
  have kill (f g : K[X]) (h : X^P ∣ f-g) : ψ f = ψ g := by
    apply (eq _ _).mpr
    change X^P ∣ f.map MvPolynomial.C - g.map MvPolynomial.C
    rw [← Polynomial.map_sub]
    exact (by simpa using map_dvd (Polynomial.mapRingHom (MvPolynomial.C : K →+* PolySlots σ K)) h)
  let φ : K →+* _ := {
    toFun := fun a => ψ (θ a)
    map_zero' := (kill _ 0 (by simpa using hn)).trans (map_zero ψ)
    map_one' := (kill _ 1 ho).trans (map_one ψ)
    map_add' := fun a b => (kill _ _ (ha a b)).trans (map_add ψ _ _)
    map_mul' := fun a b => (kill _ _ (hm a b)).trans (map_mul ψ _ _) }
  let F := MvPolynomial.eval₂Hom φ (fun i => π (Y i))
  choose T hT using fun f => Ideal.Quotient.mk_surjective (F f)
  have he (f) (g : (PolySlots σ K)[X]) : X^P ∣ T f - g ↔ F f = π g := by
    rw [← eq, show π (T f) = F f from hT f]
  have had (f g) : X^P ∣ T (f+g) - (T f + T g) := by
    rw [he, map_add, map_add, show π (T f) = F f from hT f, show π (T g) = F g from hT g]
  have hmu (f g) : X^P ∣ T (f*g) - T f * T g := by
    rw [he, map_mul, map_mul, show π (T f) = F f from hT f, show π (T g) = F g from hT g]
  have hc (a : K) : X^P ∣ T (MvPolynomial.C a) - (θ a).map MvPolynomial.C := by
    rw [he, show F (MvPolynomial.C a) = φ a from MvPolynomial.eval₂Hom_C _ _ _]; rfl
  have hx (i : σ) : X^P ∣ T (MvPolynomial.X i) - Y i := by
    rw [he]; exact MvPolynomial.eval₂Hom_X' φ (fun j => π (Y j)) i
  have lift0 {a b : (PolySlots σ K)[X]} (h : X^P ∣ a-b) : a.coeff 0 = b.coeff 0 :=
    sub_eq_zero.mp (by rw [← coeff_sub]; exact X_pow_dvd_iff.mp h 0 hP)
  refine ⟨T,?_,had,hmu,hc,hx⟩
  intro f
  induction f using MvPolynomial.induction_on with
  | C a => rw [lift0 (hc a), coeff_map, hz]
  | add f g hf hg => rw [lift0 (had f g), coeff_add, hf, hg]
  | mul_X f i hf => rw [lift0 (hmu f _), mul_coeff_zero, hf, lift0 (hx i), hY]

#print axioms extendShift
end Buchi.S9
