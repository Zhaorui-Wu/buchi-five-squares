import LocalShift

open Polynomial Buchi.S9
namespace Buchi.S10

/-- An eliminant independent of the positive second slots bounds the
    projection to the second base coordinate, even for infinite fibres. -/
theorem finite_projection {k L : Type} [Field k] [Field L]
    (ρ : Slots k 21 →+* L) (hρ : Function.Injective ρ)
    (o : Set (PairSlots k 21)) (G : (Slots k 21)[X]) (hg : G ≠ 0)
    (hmem : MvPolynomial.C G ∈ Ideal.span o) :
    ((fun v : Fin 22 → L => v 0) ''
      MvPolynomial.zeroLocus L (Ideal.span (specializeS ρ '' o))).Finite := by
  classical
  have him : specializeS ρ (MvPolynomial.C G) ∈ Ideal.span (specializeS ρ '' o) := by
    rw [← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ hmem
  apply (G.map ρ).roots.toFinset.finite_toSet.subset
  rintro _ ⟨v, hv, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots_map_of_injective hρ hg]
  have he : (MvPolynomial.aeval (R := L) v).toRingHom.comp
      ((specializeS ρ).comp MvPolynomial.C) = eval₂RingHom ρ (v 0) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp
    · simp [specializeS]
  exact (DFunLike.congr_fun he G).symm.trans (hv _ him)

#print axioms finite_projection
end Buchi.S10
