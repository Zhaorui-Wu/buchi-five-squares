import Mathlib

open MvPolynomial
namespace Buchi.S9

/-- Independent residues lift together with one nonzero element lost
    by specialization. No assumptions about a compactification. -/
theorem oneMore {L R k ι : Type*} [Field L] [CommRing R] [IsDomain R]
    [Field k] [Algebra L R] [Algebra L k] (res : R →ₐ[L] k)
    (x : ι → R) (hx : AlgebraicIndependent L (res ∘ x))
    (u : R) (hu : u ≠ 0) (h0 : res u = 0) :
    AlgebraicIndependent L (fun o : Option ι => o.elim u x) := by
  have hi := hx.of_comp res
  apply (hi.option_iff_transcendental u).mpr
  intro ha
  obtain ⟨r, hr, y, hy⟩ := ha.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hu)
  obtain ⟨p, rfl⟩ := hi.aevalEquiv.surjective r
  have h : aeval (res ∘ x) p = (0 : k) := by
    have he : (aeval (res ∘ x) : MvPolynomial ι L →ₐ[L] k) = res.comp (aeval x) := by
      ext
      simp
    rw [he, AlgHom.comp_apply]
    change res (algebraMap (Algebra.adjoin L (Set.range x)) R (hi.aevalEquiv p)) = 0
    rw [hy, map_mul, h0, zero_mul]
  exact hr (by rw [hx.eq_zero_of_aeval_eq_zero _ h, map_zero])

#print axioms oneMore
end Buchi.S9
