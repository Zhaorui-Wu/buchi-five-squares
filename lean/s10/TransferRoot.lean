import GenericLift
import LocalShift

open MvPolynomial Buchi.S9
open scoped Polynomial
namespace Buchi.S10
noncomputable section
variable {k E L : Type} [Field k] [Field E] [Field L] [IsAlgClosed L]

/-- Equal kernels identify the two image rings. Extend the resulting embedding
    first to the fraction field and then to its algebraic closure. -/
theorem extend_fraction {R : Type} [CommRing R] (r : R →+* E) (r' : R →+* L)
    (hker : ∀ b, r b = 0 ↔ r' b = 0)
    (hfrac : ∀ e : E, ∃ b c, r c ≠ 0 ∧ e = r b / r c) :
    ∃ g : AlgebraicClosure E →+* L, ∀ b, g (algebraMap E _ (r b)) = r' b := by
  have hle : RingHom.ker r.rangeRestrict ≤ RingHom.ker r' := by
    rw [RingHom.ker_rangeRestrict]
    exact fun b hb => (hker b).mp hb
  let ψ : r.range →+* L :=
    r.rangeRestrict.liftOfSurjective r.rangeRestrict_surjective ⟨r',hle⟩
  have hψ (b : R) : ψ (r.rangeRestrict b) = r' b :=
    RingHom.liftOfSurjective_comp_apply _ _ ⟨r',hle⟩ b
  have hinj : Function.Injective ψ := by
    intro u v
    obtain ⟨a,rfl⟩ := r.rangeRestrict_surjective u
    obtain ⟨b,rfl⟩ := r.rangeRestrict_surjective v
    rw [hψ,hψ,← sub_eq_zero,← map_sub,← hker,map_sub,sub_eq_zero]
    exact fun h => Subtype.ext h
  let : IsFractionRing r.range E := by
    apply IsFractionRing.of_field
    intro e
    obtain ⟨b,c,_,he⟩ := hfrac e
    exact ⟨r.rangeRestrict b,r.rangeRestrict c,he⟩
  let ι : E →+* L := IsFractionRing.lift hinj
  let : Algebra E L := ι.toAlgebra
  let φ : AlgebraicClosure E →ₐ[E] L := IsAlgClosed.lift
  refine ⟨φ.toRingHom,fun b => (φ.commutes (r b)).trans ?_⟩
  exact (IsFractionRing.lift_algebraMap (K := E) hinj (r.rangeRestrict b)).trans (hψ b)

/-- Transport the affine root to a chosen closed field, restoring the base
    coordinate while keeping all positive slots on the same field embedding. -/
theorem transfer_root (p : ℕ) [Fact p.Prime]
    (f : MvPolynomial (Increments 21) k) (r : (Slots k 21)[X] →+* E)
    (ρ : Slots k 21 →+* L) (y : L)
    (hker : ∀ b, r b = 0 ↔ Polynomial.eval₂RingHom ρ y b = 0)
    (hfrac : ∀ e : E, ∃ b c, r c ≠ 0 ∧ e = r b / r c)
    (n : ℕ) (W : Fin 21 → AlgebraicClosure E)
    (h : ∀ i : Increments 21 →₀ ℕ, wt p i ≤ n →
      eval₂Hom (algebraMap E (AlgebraicClosure E)) W (affineRows p f r i) = 0) :
    ∃ v : Fin 22 → L, v 0 = y ∧ ∀ i : Increments 21 →₀ ℕ, wt p i ≤ n →
      eval v (specializeS ρ ((pairShift k 21 p f).coeff i)) = 0 := by
  obtain ⟨g,hg⟩ := extend_fraction (R := (Slots k 21)[X]) (E := E) (L := L)
    r (Polynomial.eval₂RingHom ρ y) hker hfrac
  let v : Fin 22 → L := Fin.cons y (fun i => g (W i))
  have he : (eval v).comp (specializeS ρ) =
      g.comp ((eval₂Hom (algebraMap E (AlgebraicClosure E)) W).comp (MvPolynomial.map r)) := by
    apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro a
        simp [specializeS,hg]
      · simp [specializeS,hg,v]
    · intro i
      simp [specializeS,v]
  refine ⟨v,Fin.cons_zero _ _,fun i hi => ?_⟩
  change ((eval v).comp (specializeS ρ)) _ = _
  rw [he]
  exact (congrArg g (h i hi)).trans (map_zero g)

#print axioms extend_fraction
#print axioms transfer_root
end
end Buchi.S10
