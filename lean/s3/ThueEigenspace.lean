import Mathlib

/-! Projection to the characters of the cyclic automorphism in the
superelliptic model of the Thue equation (§3). -/

open IntermediateField
namespace Buchi.S3.Thue

section
variable {k V ι : Type} [Field k] [AddCommGroup V] [Module k V] [DecidableEq ι]

/-- A stable subspace contains each component of a sum of eigenvectors
with distinct eigenvalues. No assumption that the map is diagonalizable. -/
theorem eigen_sum (f : V →ₗ[k] V) (W : Submodule k V)
    (hw : ∀ x ∈ W, f x ∈ W) (c : ι → k) (hc : Function.Injective c)
    (s : Finset ι) (v : ι → V) (hv : ∀ i, f (v i) = c i • v i)
    (hz : ∑ i ∈ s, v i ∈ W) : ∀ i ∈ s, v i ∈ W := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hz
    let w := fun i => (c i - c a) • v i
    have he (i) : f (w i) = c i • w i := by
      simp only [w, map_smul, hv]
      exact smul_comm _ _ _
    have hw' : ∑ i ∈ s, w i ∈ W := by
      have h := W.sub_mem (hw _ hz) (W.smul_mem (c a) hz)
      rw [map_add, hv, smul_add, add_sub_add_left_eq_sub, map_sum,
        Finset.smul_sum, ← Finset.sum_sub_distrib] at h
      simpa only [w, sub_smul, hv] using h
    have hs (i) (hi : i ∈ s) : v i ∈ W := by
      have hna : i ≠ a := by rintro rfl; exact ha hi
      exact (W.smul_mem_iff (sub_ne_zero.mpr (hc.ne hna))).mp (ih w he hw' i hi)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa using W.sub_mem hz (W.sum_mem hs)
    · exact hs i hi

end

variable {k F E : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
  [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
  {j : ℕ} {u : E} {f : F}

private theorem basis_sum (b : PowerBasis F E) (hd : b.dim = j) (hgen : b.gen = u) (z : E) :
    ∃ v : Fin j → F, (∑ i : Fin j, u^i.val * algebraMap F E (v i)) = z := by
  subst j
  subst u
  refine ⟨b.basis.repr z, ?_⟩
  simpa only [b.basis_eq_pow, Algebra.smul_def, mul_comm] using b.basis.sum_repr z

/-- In the Kummer field, every stable space splits term by term in the power basis. -/
theorem kummer_components (hj : 0 < j) (hu : u^j = algebraMap F E f)
    (hmin : Polynomial.X^j - Polynomial.C f = minpoly F u) (ht : F⟮u⟯ = ⊤)
    (W : Submodule k E) (hw : ∀ τ : E ≃ₐ[F] E, ∀ z ∈ W, τ z ∈ W)
    {z : E} (hz : z ∈ W) :
    ∃ v : Fin j → F, (∑ i : Fin j, u^i.val * algebraMap F E (v i)) = z ∧
      ∀ i : Fin j, u^i.val * algebraMap F E (v i) ∈ W := by
  have hi : IsIntegral F u := IsIntegral.of_pow (n := j) hj
    (by rw [hu]; exact isIntegral_algebraMap)
  obtain ⟨v, hv⟩ := basis_sum (PowerBasis.ofAdjoinSimpleEqTop hi ht)
    (by rw [PowerBasis.ofAdjoinSimpleEqTop_dim, ← hmin, Polynomial.natDegree_X_pow_sub_C])
    (PowerBasis.ofAdjoinSimpleEqTop_gen hi ht) z
  have : NeZero (j : k) := ⟨Nat.cast_ne_zero.mpr hj.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k j
  let b := PowerBasis.ofAdjoinSimpleEqTop hi ht
  have hb : b.gen = u := PowerBasis.ofAdjoinSimpleEqTop_gen hi ht
  have hroot : Polynomial.aeval (algebraMap k E ζ * u) (minpoly F b.gen) = 0 := by
    rw [hb, ← hmin, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      mul_pow, ← map_pow, hζ.pow_eq_one, map_one, one_mul, hu, sub_self]
  have : Module.Finite F E := b.finite
  let τ := AlgEquiv.ofBijective (b.lift _ hroot) (AlgHom.bijective _)
  have hτ : τ u = algebraMap k E ζ * u :=
    (congrArg τ hb.symm).trans (b.lift_gen _ hroot)
  let c : Fin j → k := fun i => ζ ^ i.val
  have hc : Function.Injective c := fun i l he => Fin.ext (hζ.pow_inj i.isLt l.isLt he)
  let w := fun i : Fin j => u^i.val * algebraMap F E (v i)
  let T : E →ₗ[k] E := (τ.restrictScalars k).toLinearEquiv.toLinearMap
  have he (i) : T (w i) = c i • w i := by
    change τ (u^i.val * algebraMap F E (v i)) = _
    rw [map_mul, map_pow, hτ, τ.commutes, mul_pow, ← map_pow, mul_assoc]
    exact (Algebra.smul_def _ _).symm
  have hw' : ∑ i, w i ∈ W := by unfold w; rwa [hv]
  exact ⟨v, hv, fun i => eigen_sum T W (hw τ) c hc Finset.univ w he hw' i (Finset.mem_univ i)⟩

#print axioms kummer_components
end Buchi.S3.Thue
