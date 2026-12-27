import JointSlots
import BoxBase
import WittScale

open Polynomial

namespace Buchi.S9
noncomputable section

variable (p : ℕ) {m : ℕ} {R S : Type} [CommRing R] [CommRing S]

/-- A finite list of positive Witt coordinates with zeroth coordinate zero. -/
def positiveWitt (z : Fin m → R) : WittVector p R :=
  WittVector.mk p fun
    | 0 => 0
    | j+1 => if hj : j < m then z ⟨j,hj⟩ else 0

variable [Fact p.Prime]

theorem map_positiveWitt (φ : R →+* S) (z : Fin m → R) :
    WittVector.map φ (positiveWitt p z) = positiveWitt p (fun i => φ (z i)) := by
  ext j
  cases j with
  | zero => simp [positiveWitt]
  | succ j => by_cases h : j < m <;> simp [positiveWitt,h]

namespace WittTail

abbrev A (R : Type) [CommRing R] (m : ℕ) := MvPolynomial (Fin m) R[X]

def wt (i : Fin m) := p ^ (i.val+1)

def base (z : Fin m → R) (i : Fin m) : A R m :=
  MvPolynomial.C (X ^ wt p i * C (z i))

def tail (z : Fin m → R) (i : Fin m) : A R m :=
  (positiveWitt p (base p z) + positiveWitt p MvPolynomial.X).coeff (i.val+1) -
    MvPolynomial.X i

theorem positive_scale (φ : R →+* R[X]) (a : Fin m → R)
    (ha : ∀ i, φ (a i) = X ^ wt p i * C (a i)) :
    WittVector.map φ (positiveWitt p a) =
      Buchi.Witt.scaleSlots p X (WittVector.map C (positiveWitt p a)) := by
  apply WittVector.ext
  intro j
  cases j with
  | zero => simp [positiveWitt,Buchi.Witt.scaleSlots]
  | succ j =>
    by_cases h : j < m
    · simpa [positiveWitt,Buchi.Witt.scaleSlots,h,wt] using ha ⟨j,h⟩
    · simp [positiveWitt,Buchi.Witt.scaleSlots,h]

theorem scale (z : Fin m → R) (i : Fin m) :
    slotScale (xScale R) (wt p) (tail p z i) = X ^ wt p i * C (tail p z i) := by
  let φ := slotScale (xScale R) (wt p (m := m))
  have hb : ∀ j, φ (base p z j) = X ^ wt p j * C (base p z j) := by
    intro j
    simp [φ, base, slotScale, xScale, mul_pow]
    rw [← mul_assoc, mul_comm]
  have hx : ∀ j, φ (MvPolynomial.X j) = X ^ wt p j * C (MvPolynomial.X j) := by
    intro j
    simp [φ,slotScale]
  have hh : WittVector.map φ (positiveWitt p (base p z) + positiveWitt p MvPolynomial.X) =
      Buchi.Witt.scaleSlots p X
        (WittVector.map C (positiveWitt p (base p z) + positiveWitt p MvPolynomial.X)) := by
    rw [map_add, positive_scale p φ _ hb, positive_scale p φ _ hx, Buchi.Witt.scale_add,
      ← map_add]
  change φ _ = _
  rw [tail, map_sub, hx, map_sub]
  exact (congrArg (fun a : WittVector p (A R m)[X] => a.coeff (i.val+1) -
    X ^ wt p i * C (MvPolynomial.X i)) hh).trans (_root_.mul_sub _ _ _).symm

theorem at_zero (z : Fin m → R) (i : Fin m) :
    MvPolynomial.map (evalRingHom 0) (tail p z i) = 0 := by
  let φ : A R m →+* MvPolynomial (Fin m) R := MvPolynomial.map (evalRingHom 0)
  have hzero : WittVector.map φ (positiveWitt p (base p z)) = 0 := by
    ext j
    cases j with
    | zero => simp [positiveWitt]
    | succ j =>
      have hp := (Fact.out : p.Prime).pos
      by_cases h : j < m <;> simp [positiveWitt, h, base, φ, wt,
        zero_pow (pow_pos hp _).ne']
  change φ _ = _
  rw [tail, map_sub, ← WittVector.map_coeff, map_add, hzero, zero_add, WittVector.map_coeff]
  simp [positiveWitt]

/-- The common dilation has positive degree in the integral parameter
whenever its coefficient is nonzero, leaving strictly less weight for x. -/
theorem strict (z : Fin m → R) (i : Fin m) (e : Fin m →₀ ℕ)
    (he : e ∈ (tail p z i).support) :
    Finsupp.weight (wt p) e < wt p i := by
  have hs : (slotScale (xScale R) (wt p) (tail p z i)).natDegree ≤ wt p i := by
    rw [scale]
    exact natDegree_mul_le.trans (by simpa using natDegree_X_pow_le (R := A R m) (wt p i))
  have hb := slotScale_coeff_bound _ _ _ e _ hs
  by_contra! h
  rw [Nat.sub_eq_zero_of_le h] at hb
  let f := (tail p z i).coeff e
  have h0 : f.eval 0 = 0 := by
    have hc := congrArg (fun g : MvPolynomial (Fin m) R => g.coeff e) (at_zero p z i)
    simp only [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hc
    exact hc
  have hsc : (evalRingHom 0).comp (xScale R) = C.comp (evalRingHom 0) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [xScale]
    · simp [xScale]
  have hv : (xScale R f).eval 0 = 0 := by
    have h' : (xScale R f).eval 0 = C (f.eval 0) := DFunLike.congr_fun hsc f
    rw [h',h0,map_zero]
  have hconst : (xScale R f).eval 1 = (xScale R f).eval 0 := by
    rw [show xScale R f = _ from eq_C_of_natDegree_le_zero hb,eval_C,eval_C]
  exact (MvPolynomial.mem_support_iff.mp he) ((xScale_one R f).symm.trans (hconst.trans hv))

theorem stronger (d : Fin m → ℕ) (hd : Monotone d) (hp : ∀ i, 0 < d i)
    (i : Fin m) (e : Fin m →₀ ℕ) (he : Finsupp.weight (wt p) e < wt p i) :
    W (fun j => d j * wt p j) (Finsupp.equivFunOnFinite e) < d i * wt p i := by
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left he (hp i))
  rw [W, Finsupp.weight_eq_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change d j * wt p j * e j ≤ d i * (e j * wt p j)
  by_cases hj : e j = 0
  · simp [hj]
  have hji : j ≤ i := by
    by_contra! hlt
    have hle : wt p i ≤ wt p j :=
      Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.add_le_add_right hlt.le 1)
    have hmul : wt p j ≤ e j * wt p j := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj)
    rw [Finsupp.weight_eq_sum] at he
    exact he.not_ge (hle.trans (hmul.trans (Finset.single_le_sum
      (f := fun j => e j • wt p j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))))
  rw [mul_assoc, mul_comm (wt p j)]
  exact Nat.mul_le_mul_right _ (hd hji)

theorem specialize (φ : R →+* S) (z : Fin m → R) (x : Fin m → S) (i : Fin m) :
    (positiveWitt p (fun j => φ (z j)) + positiveWitt p x).coeff (i.val+1) =
      x i + MvPolynomial.eval₂Hom (φ.comp (evalRingHom 1)) x (tail p z i) := by
  let ψ := MvPolynomial.eval₂Hom (φ.comp (evalRingHom 1)) x
  have hb : WittVector.map ψ (positiveWitt p (base p z)) =
      positiveWitt p (fun j => φ (z j)) := by
    rw [map_positiveWitt]
    simp [ψ,base]
  have hx : WittVector.map ψ (positiveWitt p MvPolynomial.X) = positiveWitt p x := by
    rw [map_positiveWitt]
    simp [ψ]
  change _ = x i + ψ _
  rw [tail, map_sub, ← WittVector.map_coeff, map_add, hb, hx,
    show ψ (MvPolynomial.X i) = x i by simp [ψ], add_sub_cancel]

end WittTail

open WittTail in
/-- Integral Witt translation is triangular for all positive monotone
multipliers of the natural Witt weights, including 1 and i+2. -/
theorem witt_triangular {K : Type} [Field K] (V : ValuationSubring K)
    (z : Fin m → V) (x : Fin m → K)
    (d : Fin m → ℕ) (hd : Monotone d) (hp : ∀ i, 0 < d i) :
    ∃ (T : Fin m → Finset (Fin m → ℕ)) (c : Fin m → (Fin m → ℕ) → K),
      (∀ i, ∀ b ∈ T i, c i b ∈ V) ∧
      (∀ i, ∀ b ∈ T i, W (fun j => d j * p ^ (j.val+1)) b < d i * p ^ (i.val+1)) ∧
      (∀ i, (positiveWitt p (fun j => (z j : K)) + positiveWitt p x).coeff (i.val+1) =
        x i + ∑ b ∈ T i, c i b * ∏ j, x j ^ b j) := by
  classical
  let φ := (algebraMap V K).comp (evalRingHom (1 : V))
  let e : (Fin m →₀ ℕ) ≃ (Fin m → ℕ) := Finsupp.equivFunOnFinite
  refine ⟨fun i => (tail p z i).support.map e.toEmbedding,
    fun i b => φ ((tail p z i).coeff (e.symm b)), ?_, ?_, ?_⟩
  · intro i b _
    exact (Polynomial.eval 1 ((tail p z i).coeff (e.symm b))).property
  · intro i b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    exact stronger p d hd hp i a (strict p z i a ha)
  · intro i
    refine (specialize p (algebraMap V K) z x i).trans ?_
    congr 1
    rw [(tail p z i).as_sum, map_sum, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro a _
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl

#print axioms witt_triangular
end
end Buchi.S9
