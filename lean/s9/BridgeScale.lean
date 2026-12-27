import BridgeMap
import BridgeWeight
import FinalVertical
open Polynomial
namespace Buchi.S9
noncomputable section

variable {σ A K : Type} [CommRing A] [Field K]

/-- First-vector scaling on the coefficient ring of the second-vector
    lift. δ grades x, and w grades the positive coordinates Z. -/
def slotScale (δ : A →+* A[X]) (w : σ → ℕ) :
    MvPolynomial σ A →+* (MvPolynomial σ A)[X] :=
  MvPolynomial.eval₂Hom ((mapRingHom MvPolynomial.C).comp δ)
    (fun i => X^(w i) * C (MvPolynomial.X i))

theorem slotScale_one (δ : A →+* A[X]) (w : σ → ℕ)
    (hδ : ∀ a, (δ a).eval 1 = a) (r : MvPolynomial σ A) :
    (slotScale δ w r).eval 1 = r := by
  induction r using MvPolynomial.induction_on with
  | C c => simp [slotScale,eval_one_map,hδ]
  | add f g hf hg => rw [map_add, eval_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul,eval_mul,hf]
    simp [slotScale]

theorem slotScale_bound (δ : A →+* A[X]) (w : σ → ℕ) (α : A →+* K)
    (r : MvPolynomial σ A) : SlotBound w ((slotScale δ w r).map (MvPolynomial.map α)) := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    simp only [slotScale,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,coe_mapRingHom,
      Polynomial.map_map,MvPolynomial.map_comp_C]
    simpa only [Polynomial.map_map] using SlotBound.scalar w ((δ c).map α)
  | add f g hf hg =>
    rw [map_add,Polynomial.map_add]
    exact hf.add hg
  | mul_X f i hf =>
    rw [map_mul,Polynomial.map_mul]
    apply hf.mul
    simpa [slotScale] using SlotBound.slot (K := K) w i

/-- The parameter for the ordinary x-weight is the outer indeterminate. -/
def xScale (k : Type) [CommRing k] : k[X] →+* k[X][X] :=
  eval₂RingHom (C.comp C) (X * C X)

theorem xScale_one (k : Type) [CommRing k] (r : k[X]) :
    (xScale k r).eval 1 = r := by
  suffices (evalRingHom 1).comp (xScale k) = RingHom.id _ from DFunLike.congr_fun this r
  apply Polynomial.ringHom_ext
  · intro c
    simp [xScale]
  · simp [xScale]

/-- Ignore the second positive slots W, and specialize x,y at the
    curve point. The first positive slots remain indeterminates. -/
def curveSlots (α : A →+* K) (z : K) (m : ℕ) :
    Slots (MvPolynomial σ A) m →+* MvPolynomial σ K :=
  (curveValue α z).comp MvPolynomial.constantCoeff

theorem scaled_curve (δ : A →+* A[X]) (w : σ → ℕ) (hδ : ∀ a, (δ a).eval 1 = a)
    (α : A →+* K) (z : K) (m p : ℕ) (H : (MvPolynomial σ A)[X]) :
    let F := (rawScale (slotScale δ w) m p (MvPolynomial.C H)).map (curveSlots α z m)
    SlotBound w F ∧ F.eval 1 = curveValue α z H := by
  let ψ := (mapRingHom (curveSlots α z m)).comp
    ((rawScale (slotScale δ w) m p).comp MvPolynomial.C)
  change SlotBound w (ψ H) ∧ (ψ H).eval 1 = curveValue α z H
  have hC (r : MvPolynomial σ A) :
      ψ (C r) = (slotScale δ w r).map (MvPolynomial.map α) := by
    simp only [ψ, RingHom.comp_apply, coe_mapRingHom, rawScale, MvPolynomial.eval₂Hom_C,
      coe_eval₂RingHom,eval₂_C,Polynomial.map_map]
    have he : (curveSlots (σ := σ) α z m).comp (MvPolynomial.C.comp C) =
        MvPolynomial.map α := by
      apply RingHom.ext
      intro f
      simp [curveSlots,curveValue]
    rw [he]
  have hX : ψ X = X * C (MvPolynomial.C z) := by
    simp [ψ,rawScale,curveSlots,curveValue]
  induction H using Polynomial.induction_on with
  | C r =>
    rw [hC,eval_one_map,slotScale_one δ w hδ]
    exact ⟨slotScale_bound δ w α r, by simp [curveValue]⟩
  | add f g hf hg =>
    rw [map_add,map_add,eval_add,hf.2,hg.2]
    exact ⟨hf.1.add hg.1,rfl⟩
  | monomial n r ih =>
    rw [pow_succ,← mul_assoc,map_mul ψ,map_mul (curveValue α z),hX,eval_mul,ih.2]
    constructor
    · apply ih.1.mul
      rw [← pow_one (X : (MvPolynomial σ K)[X])]
      apply SlotBound.term
      classical
      intro d hd
      rw [MvPolynomial.support_C] at hd
      split at hd
      · simp at hd
      · rw [Finset.mem_singleton] at hd
        simp [hd]
    · simp [curveValue]

/-- Convert the raw degree after v=y^P into the original positive-slot
    weight bound before expansion, with no extra factor of P. -/
theorem specialized_weight (δ : A →+* A[X]) (w : σ → ℕ) (hδ : ∀ a, (δ a).eval 1 = a)
    (α : A →+* K) (v : K) (m p P b : ℕ) (hv : ∃ z : K, z^P = v)
    (G : (MvPolynomial σ A)[X])
    (hdeg : (rawScale (slotScale δ w) m p (MvPolynomial.C (expand _ P G))).natDegree ≤ b) :
    ∀ d ∈ (curveValue α v G).support, Finsupp.weight w d ≤ b := by
  obtain ⟨z,rfl⟩ := hv
  obtain ⟨hs,he⟩ := scaled_curve δ w hδ α z m p (expand _ P G)
  rw [curveValue_expand] at he
  rw [← he]
  exact hs.specialize (natDegree_map_le.trans hdeg)

#print axioms specialized_weight
end
end Buchi.S9
