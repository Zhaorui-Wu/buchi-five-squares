import RankStages

open Module LinearMap
namespace Buchi.S6
noncomputable section

variable {K V W Y Z : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {n : ℕ}

/-- Rank-nullity for a map on a subspace, even if the ambient space is infinite. -/
theorem rank_restrict (P : Submodule K V) [FiniteDimensional K P] (T : V →ₗ[K] W) :
    finrank K (P.map T) + finrank K (P ⊓ ker T : Submodule K V) = finrank K P := by
  have h := (T.domRestrict P).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict] at h
  rwa [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

theorem cost_eq_image (P : Submodule K V) [FiniteDimensional K P] (T : V →ₗ[K] W) :
    stepCost P (ker T) = finrank K (P.map T) := by
  unfold stepCost
  have := rank_restrict P T
  omega

/-- The image fits in a particular subspace killed by all the selected
rows. Its dimension need never equal that of the candidate space A. -/
theorem contact_cap (P : Submodule K V) [FiniteDimensional K P] (T : V →ₗ[K] W)
    (A : Submodule K W) [FiniteDimensional K A] (H : W →ₗ[K] Y)
    (hA : ∀ x ∈ P, T x ∈ A) (hH : ∀ x ∈ P, H (T x) = 0)
    (cut cost : ℕ) (hr : cut ≤ finrank K (A.map H)) (hc : finrank K A ≤ cut + cost) :
    stepCost P (ker T) ≤ cost := by
  have hi : P.map T ≤ A ⊓ ker H := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hA x hx, mem_ker.mpr (hH x hx)⟩
  rw [cost_eq_image]
  have h := rank_restrict A H
  exact (Submodule.finrank_mono hi).trans (by omega)

variable [FiniteDimensional K V]

theorem low_cap (T : V →ₗ[K] Y) (low : ℕ) (h : finrank K (range T) ≤ low) :
    codim (ker T) ≤ low := by
  have := T.finrank_range_add_finrank_ker
  unfold codim
  omega

theorem overlap_cap (P Q : Submodule K V) (H : V →ₗ[K] Y)
    (hP : ∀ x ∈ P, H x = 0) (hQ : ∀ x ∈ Q, H x = 0)
    (saved : ℕ) (hr : saved ≤ finrank K (range H)) :
    saved ≤ codim (P ⊔ Q) := by
  have hi : P ⊔ Q ≤ ker H := sup_le (fun x hx => mem_ker.mpr (hP x hx))
    (fun x hx => mem_ker.mpr (hQ x hx))
  have := Submodule.finrank_mono hi
  have h := H.finrank_range_add_finrank_ker
  unfold codim
  omega

/-- The simultaneous list of doubly-low rows vanishes on the current
kernel and on the intersection of all earlier kernels. -/
theorem low_rows (L : Fin n → Submodule K V) (i : Fin n)
    (H : {j : Fin n // j < i} → V →ₗ[K] Y)
    (hi : ∀ j x, x ∈ L i → H j x = 0)
    (hj : ∀ j x, x ∈ L j.val → H j x = 0)
    (saved : ℕ) (hr : saved ≤ finrank K (range (LinearMap.pi H))) :
    saved ≤ codim (before ⊤ L i ⊔ L i) := by
  refine overlap_cap _ _ (LinearMap.pi H) ?_ ?_ saved hr
  · intro x hx
    exact funext (fun j => hj j x ((mem_before.mp hx).2 j.val j.property))
  · intro x hx
    exact funext (fun j => hi j x hx)

/-- At mark i, concatenate one low-degree map for every other mark and
one second-square map for every earlier mark. For n = 5 these are precisely
the four low maps and the i additional contact maps of §6. -/
def mixedRows (i : Fin n) (lo : {j : Fin n // j ≠ i} → W →ₗ[K] Y)
    (sq : {j : Fin n // j < i} → W →ₗ[K] Z) :
    W →ₗ[K] ({j : Fin n // j ≠ i} → Y) × ({j : Fin n // j < i} → Z) :=
  (LinearMap.pi lo).prod (LinearMap.pi sq)

/-- All already-paid constraints are applied on the actual restricted
source. The rank lower bound concerns the single concatenated map on A. -/
theorem contact_rows (L : Fin n → Submodule K V) (T : Fin n → V →ₗ[K] W) (i : Fin n)
    (A : Submodule K W) [FiniteDimensional K A]
    (lo : {j : Fin n // j ≠ i} → W →ₗ[K] Y)
    (sq : {j : Fin n // j < i} → W →ₗ[K] Z)
    (hA : ∀ x, (∀ j, x ∈ L j) → T i x ∈ A)
    (hlo : ∀ j x, x ∈ L j.val → lo j (T i x) = 0)
    (hsq : ∀ j x, T j.val x = 0 → sq j (T i x) = 0)
    (cut cost : ℕ) (hr : cut ≤ finrank K (A.map (mixedRows i lo sq)))
    (hc : finrank K A ≤ cut + cost) :
    stepCost (before (⨅ j, L j) (fun j => ker (T j)) i) (ker (T i)) ≤ cost := by
  refine contact_cap _ _ A (mixedRows i lo sq) ?_ ?_ cut cost hr hc
  · intro x hx
    exact hA x ((Submodule.mem_iInf _).mp (mem_before.mp hx).1)
  · intro x hx
    obtain ⟨hl,ht⟩ := mem_before.mp hx
    exact Prod.ext (funext fun j => hlo j x ((Submodule.mem_iInf _).mp hl j.val))
      (funext fun j => hsq j x (mem_ker.mp (ht j.val j.property)))

end
end Buchi.S6
