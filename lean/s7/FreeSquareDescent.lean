import FreeSquareRoot

open MvPolynomial
namespace Buchi.S7
noncomputable section
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime]

/-- Replace the cofactor vector Q by the square of a free vector R.
    Nothing on the first or third axis changes. -/
def squareCofactor (p : ℕ) [Fact p.Prime] (k : Type) [Field k] :
    MvPolynomial SquareSlots k →+* MvPolynomial SquareSlots k :=
  eval₂Hom C (fun v : SquareSlots => if v.1 = 1 then
    (squareVar p k 1 ^ 2).coeff v.2 else X v)

theorem squareCofactor_slot (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (i : Fin 3) :
    flowMap p (squareCofactor p k) (squareVar p k i) =
      if i = 1 then squareVar p k 1 ^ 2 else squareVar p k i := by
  apply TruncatedWittVector.ext
  intro j
  rw [flowMap_coeff]
  change squareCofactor p k (X (i,j)) = _
  rw [squareCofactor,eval₂Hom_X']
  split <;> rfl

private theorem residue_point {A : Type} [CommRing A] (g : A) (hg : Prime g) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (α : A →+* L),
      ∀ a, α a = 0 ↔ g ∣ a := by
  let I : Ideal A := Ideal.span {g}
  have : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hg
  let B := A ⧸ I
  let F := FractionRing B
  let L := AlgebraicClosure F
  let β := (algebraMap F L).comp (algebraMap B F)
  have hb : Function.Injective β := (algebraMap F L).injective.comp
    (IsFractionRing.injective B F)
  refine ⟨L,inferInstance,inferInstance,β.comp (Ideal.Quotient.mk I),?_⟩
  intro a
  rw [RingHom.comp_apply,map_eq_zero_iff β hb]
  exact Ideal.Quotient.eq_zero_iff_dvd _ _

local notation "g₀" => (X ((0,0) : SquareSlots) : MvPolynomial SquareSlots k)
variable [CharP k p]

/-- Over the generic point of G₀ = 0, the independent cofactor Q has
    nonzero base slot. Its square root provides a left inverse there. -/
private theorem squareCofactor_mod (hp : 21 < p) (f : MvPolynomial SquareSlots k)
    (h : g₀ ∣ squareCofactor p k f) : g₀ ∣ f := by
  obtain ⟨L,_,_,α,hα⟩ := residue_point g₀ X_prime
  let : CharP L p := charP_of_injective_ringHom (α.comp C).injective p
  have hq : (flowMap p α (squareVar p k 1)).coeff 0 ≠ 0 := by
    rw [flowMap_coeff]
    change α (X (1,0)) ≠ 0
    exact fun he => (by decide : ((0,0) : SquareSlots) ≠ (1,0))
      (X_dvd_X.mp ((hα _).mp he))
  obtain ⟨r,hr⟩ := free_square_root hp _ hq
  let ψ := eval₂Hom (α.comp C)
    (fun v : SquareSlots => if v.1 = 1 then r.coeff v.2 else α (X v))
  have hr' : flowMap p ψ (squareVar p k 1) = r := by
    apply TruncatedWittVector.ext
    intro j
    rw [flowMap_coeff]
    change ψ (X (1,j)) = _
    simp [ψ]
  have he : ψ.comp (squareCofactor p k) = α := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [squareCofactor,ψ]
    · rintro ⟨i,j⟩
      rw [RingHom.comp_apply,squareCofactor,eval₂Hom_X']
      dsimp only
      by_cases hi : i = 1
      · subst i
        rw [ite_eq_left rfl,← flowMap_coeff,map_pow,hr',hr,flowMap_coeff]
        rfl
      · simp [hi,ψ]
  rw [← hα,← he,RingHom.comp_apply]
  have hg : ψ g₀ = 0 := by
    rw [show ψ = _ from rfl,eval₂Hom_X']
    exact (hα _).mpr (dvd_refl _)
  exact zero_dvd_iff.mp (hg ▸ map_dvd ψ h)

theorem squareCofactor_descend (hp : 21 < p) (c : ℕ) (f : MvPolynomial SquareSlots k)
    (h : g₀^c ∣ squareCofactor p k f) : g₀^c ∣ f := by
  induction c generalizing f with
  | zero => simp
  | succ c ih =>
    rw [pow_succ'] at h ⊢
    obtain ⟨r,rfl⟩ := squareCofactor_mod hp f ((dvd_mul_right _ _).trans h)
    have hg : squareCofactor p k g₀ = g₀ := by
      rw [squareCofactor,eval₂Hom_X']
      rfl
    rw [map_mul,hg,mul_dvd_mul_iff_left (X_ne_zero _)] at h
    exact mul_dvd_mul_left _ (ih _ h)

#print axioms squareCofactor_descend
end
end Buchi.S7
