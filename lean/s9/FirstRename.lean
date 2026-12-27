import BridgeFinite
import FirstInput
open Polynomial
open Arithmetic.WittCoordinateVanishing.Buchi06

namespace Buchi.S9
noncomputable section
variable {k : Type} [Field k]

def vertIndex : Fin 21 ≃ Vert where
  toFun i := ⟨(0,i.val),i.isLt⟩
  invFun i := ⟨i.1.2,i.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)

def toVert (k : Type) [Field k] : Slots k 21 →+* Base9 k :=
  (MvPolynomial.rename vertIndex).toRingHom

theorem map_toVert (c : k[X][X]) :
    (c.map MvPolynomial.C).map (toVert k) = c.map MvPolynomial.C := by
  rw [Polynomial.map_map]
  congr 1
  apply RingHom.ext
  intro r
  simp [toVert]

theorem rename_ndvd {σ τ : Type} (e : σ ≃ τ) (c : k[X][X])
    (G : (MvPolynomial σ k[X])[X]) (h : ¬ c.map MvPolynomial.C ∣ G) :
    ¬ c.map MvPolynomial.C ∣ G.map (MvPolynomial.rename e).toRingHom := by
  let ι : MvPolynomial τ k[X] →+* MvPolynomial σ k[X] :=
    (MvPolynomial.rename e.symm).toRingHom
  have he : ι.comp (MvPolynomial.rename e).toRingHom = RingHom.id _ :=
    RingHom.ext (MvPolynomial.rename_leftInverse e.left_inv)
  have hm : ι.comp MvPolynomial.C = MvPolynomial.C := by
    apply RingHom.ext
    intro r
    simp [ι]
  intro hd
  have h' := map_dvd (mapRingHom ι) hd
  simp only [coe_mapRingHom, Polynomial.map_map, he, hm, Polynomial.map_id] at h'
  exact h h'

theorem vert_scale (p : ℕ) (g : Slots k 21) :
    grade9 k p (toVert k g) = (rawScale C 21 p g).map (toVert k) := by
  suffices (grade9 k p).comp (toVert k) = (mapRingHom (toVert k)).comp
      (rawScale C 21 p) from DFunLike.congr_fun this g
  apply MvPolynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro z
      simp [toVert, grade9, slotScale, xScale, rawScale]
    · simp [toVert, grade9, slotScale, xScale, rawScale]
  · intro i
    simp [toVert, grade9, slotScale, slotWeight, vertIndex, rawScale]
    rfl

theorem vert_degree (p : ℕ) (G : (Slots k 21)[X]) :
    (raw9 k p (MvPolynomial.C (G.map (toVert k)))).natDegree ≤
      (pairScale k 21 p (MvPolynomial.C G)).natDegree := by
  let τ : PairSlots k 21 →+* Slots (Base9 k) 21 :=
    MvPolynomial.map (mapRingHom (toVert k))
  have he : ((raw9 k p).comp MvPolynomial.C).comp (mapRingHom (toVert k)) =
      (mapRingHom τ).comp ((pairScale k 21 p).comp MvPolynomial.C) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, coe_mapRingHom, map_C, raw9, pairScale, rawScale,
        MvPolynomial.eval₂Hom_C, coe_eval₂RingHom, eval₂_C]
      rw [vert_scale, Polynomial.map_map, Polynomial.map_map]
      congr 1
      apply RingHom.ext
      intro z
      simp [τ]
    · simp [τ,raw9,pairScale,rawScale]
  change (((raw9 k p).comp MvPolynomial.C).comp (mapRingHom (toVert k)) G).natDegree ≤ _
  rw [he]
  exact natDegree_map_le

#print axioms vert_degree
#print axioms rename_ndvd
end
end Buchi.S9
