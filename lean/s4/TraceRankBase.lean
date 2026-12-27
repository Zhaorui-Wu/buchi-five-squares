import TraceFromRRPointed

open Matrix Module
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {k L I J : Type} [Field k] [Field L] [Fintype I] [Fintype J]

/-- Over a larger field, the same free coordinates still separate
solutions: an invertible minor of the augmented matrix stays invertible. -/
theorem solutions_baseChange (A : Matrix I J k) (φ : k →+* L) :
    finrank L (solutions (A.map φ)) ≤ finrank k (solutions A) := by
  classical
  let T := Fin (finrank k (solutions A))
  obtain ⟨r,_,_,hin⟩ := freeBasis (solutions A)
  let M : Matrix (I ⊕ T) J k := Matrix.of (Sum.elim A (fun t => Pi.single (r t) 1))
  have hm : Function.Injective M.mulVec := by
    intro y z hy
    have hh : M.mulVec (y-z) = 0 := by rw [mulVec_sub,hy,sub_self]
    apply sub_eq_zero.mp
    apply hin
    · change A.mulVec _ = 0
      exact funext fun i => congrFun hh (.inl i)
    intro t
    have ht := congrFun hh (.inr t)
    change Pi.single (r t) (1:k) ⬝ᵥ (y-z) = 0 at ht
    rwa [single_one_dotProduct] at ht
  obtain ⟨s,hs⟩ := chooseMinor M hm
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hs
  have hd' : (φ.mapMatrix (M.submatrix s id)).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (hd.map φ).ne_zero
  let V := solutions (A.map φ)
  let g : V →ₗ[L] (T → L) := LinearMap.pi (fun t => (LinearMap.proj (r t)).comp V.subtype)
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hz : (M.map φ).mulVec x.val = 0 := by
      funext i
      cases i with
      | inl i => exact congrFun (show (A.map φ).mulVec x.val = 0 from x.property) i
      | inr t =>
        have he : (M.map φ) (.inr t) = Pi.single (r t) 1 := by
          funext j
          change φ ((Pi.single (r t) (1:k) : J → k) j) = (Pi.single (r t) (1:L) : J → L) j
          by_cases hj : j = r t <;> simp [hj]
        rw [Matrix.mulVec,he,single_one_dotProduct]
        exact congrFun hx t
    apply Subtype.ext
    change x.val = 0
    apply Matrix.mulVec_injective_of_det_ne_zero hd'
    rw [mulVec_zero]
    exact funext fun j => congrFun hz (s j)
  simpa only [finrank_pi,Fintype.card_fin,T] using LinearMap.finrank_le_finrank_of_injective hg

#print axioms solutions_baseChange
end Buchi.S4.Window.NF.RR
