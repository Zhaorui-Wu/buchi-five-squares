import ParamConjugate
import ParamUnique
import ParamNormalize
import GeometricModel

open IntermediateField
namespace Buchi.S3
noncomputable section
variable {k : Type} [Field k] [CharZero k]
local notation "L" => LaurentSeries k

theorem conjugate_mem (σ : k ≃ₐ[ℚ] k) {S : Set L}
    {T : IntermediateField k L} (hs : ∀ x ∈ S, conjugate σ x ∈ T)
    {z : L} (hz : z ∈ adjoin k S) : conjugate σ z ∈ T := by
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap c => rw [conjugate_const]; exact T.algebraMap_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
  | inv _ _ hx => rw [map_inv₀]; exact T.inv_mem hx
  | mul _ _ _ _ hx hy => rw [map_mul]; exact T.mul_mem hx hy

theorem stable_generator (σ : k ≃ₐ[ℚ] k) {x y r : L}
    (hx : conjugate σ x = x) (hy : conjugate σ y = y)
    (he : k⟮r⟯ = k⟮x,y⟯) : k⟮r⟯ = k⟮conjugate σ r⟯ := by
  have forward : ∀ z ∈ k⟮r⟯, conjugate σ z ∈ k⟮conjugate σ r⟯ := by
    intro z hz
    apply conjugate_mem σ _ hz
    intro a ha
    rw [Set.mem_singleton_iff.mp ha]
    exact subset_adjoin k _ (by simp)
  have hr : r ∈ k⟮x,y⟯ := he ▸ (subset_adjoin k {r} (Set.mem_singleton r) : r ∈ k⟮r⟯)
  rw [he] at forward ⊢
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl
    · exact hx ▸ forward a (subset_adjoin k _ (by simp))
    · exact hy ▸ forward a (subset_adjoin k _ (by simp))
  · apply adjoin_le_iff.mpr
    intro a ha
    rw [Set.mem_singleton_iff.mp ha]
    apply conjugate_mem σ _ hr
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with h|h
    · rw [h,hx]; exact subset_adjoin k _ (by simp)
    · rw [h,hy]; exact subset_adjoin k _ (by simp)

theorem param_invariant [IsAlgClosed k] {x y r : L}
    (he : k⟮r⟯ = k⟮x,y⟯) (hr : r.order = -1)
    (h₁ : r.coeff (-1) = 1) (h₀ : r.coeff 0 = 0)
    (σ : k ≃ₐ[ℚ] k) (hx : conjugate σ x = x) (hy : conjugate σ y = y) :
    conjugate σ r = r := by
  symm
  exact param_unique hr h₁ h₀ ((conjugate_order σ r).trans hr)
    (by rw [conjugate_coeff,h₁,map_one]) (by rw [conjugate_coeff,h₀,map_zero])
    (stable_generator σ hx hy he)

#print axioms param_invariant
end
end Buchi.S3
