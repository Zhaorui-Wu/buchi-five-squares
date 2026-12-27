import BoundedEliminate06
import WittNumerator06

open BuchiS8 MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.FinsuppWeightTheory
open WittVectorDegrees.WeightedHomogeneousComponentEqZeroTheory
open WittVector

namespace Arithmetic.WittCoordinateVanishing.Buchi06
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CommRing S] [Algebra K S]

abbrev XY := elimInr (depInProof 2 22)
def clearing (p : ℕ) (v : XY) := levelCost p v.1.2
def raw3 (p : ℕ) (v : Pos) := p^v.1.2

def liftedSlot (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (v : XY) : MvPolynomial Pos K :=
  slotNumer (aevalIdentity p (depInProof 3 22) K 2)
    (aevalIdentity p (depInProof 3 22) K v.1.1.castSucc) v.1.2

def zBase : Pos := ⟨(2,0), by decide⟩

def homInput (p : ℕ) [Fact p.Prime] (N : ℕ) (f : MvPolynomial XY K) : MvPolynomial Pos K :=
  ∑ a ∈ f.support, C (f.coeff a) * X zBase ^ (N - Finsupp.weight (clearing p) a) *
    ∏ v ∈ a.support, liftedSlot p K v ^ a v

private theorem scaleId (i : Fin 3) :
    WittVector.map (aevalIdentity_26 (R := K) (raw3 p)).toRingHom
      (aevalIdentity p (depInProof 3 22) K i) =
    teichmuller p Polynomial.X * WittVector.map Polynomial.C
      (aevalIdentity p (depInProof 3 22) K i) := by
  rw [← Buchi.Witt.scale_eq]
  apply WittVector.ext
  intro j
  simp only [map_coeff, Buchi.Witt.scaleSlots, coeff_mk, aevalIdentity]
  split
  · erw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aevalIdentity_26, aeval_X]
    exact mul_comm _ _
  · simp

theorem liftedSlot_scale (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (v : XY) :
    aevalIdentity_26 (raw3 p) (liftedSlot p K v) =
    Polynomial.X ^ clearing p v * Polynomial.C (liftedSlot p K v) := by
  change (aevalIdentity_26 (R := K) (raw3 p)).toRingHom _ = _
  unfold liftedSlot
  rw [slotNumer_map, scaleId, scaleId, slotNumer_scale, slotNumer_map]
  rfl

private theorem weightedProd {U : Type} [CommRing U] (t : U) (g : XY → U)
    (h : XY → ℕ) (a : XY →₀ ℕ) :
    (∏ v ∈ a.support, (t ^ h v * g v) ^ a v) =
      t ^ Finsupp.weight h a * ∏ v ∈ a.support, g v ^ a v := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem slide {T : Type} [CommRing T] (a b c d e : T) :
    a * (b*c) * (d*e) = c*d*(a*b*e) := by ac_rfl

theorem input_scale (p : ℕ) [Fact p.Prime] (N : ℕ) (f : MvPolynomial XY K)
    (hf : ExpCardCondition (clearing p) f N) :
    aevalIdentity_26 (raw3 p) (homInput p N f) =
      Polynomial.X ^ N * Polynomial.C (homInput p N f) := by
  unfold homInput
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hz : aevalIdentity_26 (R := K) (raw3 p) (X zBase) =
      Polynomial.C (X zBase) * Polynomial.X := by
    rw [aevalIdentity_26, aeval_X]
    simp [raw3, zBase]
  have hc : aevalIdentity_26 (R := K) (raw3 p) (C (f.coeff a)) =
      Polynomial.C (C (f.coeff a)) := by
    simp [aevalIdentity_26, Polynomial.algebraMap_apply, algebraMap_eq]
  simp only [map_mul, map_pow, map_prod, hz, hc, liftedSlot_scale]
  rw [weightedProd, mul_pow]
  have he : (Polynomial.X : Polynomial (MvPolynomial Pos K)) ^ N =
      Polynomial.X ^ (N - Finsupp.weight (clearing p) a) *
        Polynomial.X ^ Finsupp.weight (clearing p) a := by
    rw [← pow_add, Nat.sub_add_cancel (hf a ha)]
  rw [he]
  exact slide _ _ _ _ _

theorem input_homogeneous (p : ℕ) [Fact p.Prime] (n : ℕ) (f : MvPolynomial XY K)
    (hf : ExpCardCondition (clearing p) f (n*p^21)) :
    homInput p (n*p^21) f ∈ submoduleDep_2 p (depInProof 3 22) K 1 (n:ℝ) := by
  classical
  let N := n*p^21
  have he := congrArg (fun F => Polynomial.coeff F N) (input_scale p N f hf)
  simp only [aevalIdentityEqWeightedHomogeneous, mul_comm (Polynomial.X ^ N),
    Polynomial.coeff_C_mul_X_pow, ite_true] at he
  refine depIffSupport_2.2 fun a ha => ?_
  have hw : Finsupp.weight (raw3 p) a = N := by
    by_contra h
    have hc := congrArg (fun F : MvPolynomial Pos K => F.coeff a) he
    apply mem_support_iff.mp ha
    simpa [coeff_weightedHomogeneousComponent, h] using hc.symm
  have hpos : 0 < (p:ℝ)^21 := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  apply (mul_left_injective₀ hpos.ne')
  have hraw : asIdealEqP p 1 a * (p:ℝ)^21 = (Finsupp.weight (raw3 p) a : ℝ) :=
    Buchi.S8.rawWeight (fun i : Pos => i.1.2) p (Fact.out : p.Prime).pos a
  dsimp only
  rw [hraw, hw]
  simp [N]

def chart (z : WittVector p S) (x : Pt p (Fin 2) S) : Pt p (Fin 3) S :=
  Fin.snoc (α := fun _ => WittVector p S) (fun i => z * x i) z

@[simp] theorem chart_last (z : WittVector p S) (x : Pt p (Fin 2) S) :
    chart z x 2 = z := Fin.snoc_last _ _

@[simp] theorem chart_first (z : WittVector p S) (x : Pt p (Fin 2) S) (i : Fin 2) :
    chart z x i.castSucc = z * x i := Fin.snoc_castSucc _ _ _

private theorem ev_id_trunc (y : Pt p (Fin 3) S) (i : Fin 3) (j : ℕ) (hj : j < 22) :
    truncate (j+1) (WittVector.map (ev K (depInProof 3 22) y).toRingHom
      (aevalIdentity p (depInProof 3 22) K i)) = truncate (j+1) (y i) := by
  apply TruncatedWittVector.ext
  intro k
  have hk : k.val < depInProof 3 22 i := Nat.lt_of_lt_of_le k.isLt hj
  erw [coeff_truncate, coeff_truncate, map_coeff, aevalIdentity, coeff_mk, dite_eq_left hk,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ev, aeval_X]

theorem eval_liftedSlot [CharP S p] (z : WittVector p S) (x : Pt p (Fin 2) S) (v : XY) :
    ev K (depInProof 3 22) (chart z x) (liftedSlot p K v) =
      z.coeff 0 ^ clearing p v * (x v.1.1).coeff v.1.2 := by
  change (ev K (depInProof 3 22) (chart z x)).toRingHom _ = _
  unfold liftedSlot
  rw [slotNumer_map, slotNumer_congr _ (ev_id_trunc (K := K) _ _ _ v.2)
    (ev_id_trunc (K := K) _ _ _ v.2), chart_last, chart_first]
  exact slotNumer_cancel _ _ _

theorem eval_input [CharP S p] (z : WittVector p S) (x : Pt p (Fin 2) S)
    (N : ℕ) (f : MvPolynomial XY K) (hf : ExpCardCondition (clearing p) f N) :
    ev K (depInProof 3 22) (chart z x) (homInput p N f) =
      z.coeff 0 ^ N * ev K (depInProof 2 22) x f := by
  classical
  conv_rhs => rw [f.as_sum]
  unfold homInput
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hz : ev K (depInProof 3 22) (chart z x) (X zBase) = z.coeff 0 := by
    rw [ev, aeval_X]
    exact congrArg (fun u : WittVector p S => u.coeff 0) (chart_last z x)
  have hc : ev K (depInProof 3 22) (chart z x) (C (f.coeff a)) =
      algebraMap K S (f.coeff a) := by simp [ev]
  simp only [map_mul, map_pow, map_prod, eval_liftedSlot, hz, hc]
  rw [weightedProd, ev, aeval_monomial]
  have he : z.coeff 0 ^ N = z.coeff 0 ^ (N - Finsupp.weight (clearing p) a) *
      z.coeff 0 ^ Finsupp.weight (clearing p) a := by
    rw [← pow_add, Nat.sub_add_cancel (hf a ha)]
  rw [he, Finsupp.prod]
  ac_rfl

theorem eval_id (p : ℕ) [Fact p.Prime] (K : Type) [Field K] :
    ev K (depInProof 2 22) (aevalIdentity p (depInProof 2 22) K) =
      AlgHom.id K (MvPolynomial XY K) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [ev, aevalIdentity, i.2]
  rfl

theorem recover_input [CharP K p] (N : ℕ) (f : MvPolynomial XY K)
    (hf : ExpCardCondition (clearing p) f N) :
    ev K (depInProof 3 22) (chart 1 (aevalIdentity p (depInProof 2 22) K))
      (homInput p N f) = f := by
  rw [eval_input _ _ _ _ hf, eval_id]
  simp

def baseWeight (p : ℕ) (v : XY) := p^v.1.2
def energy (p : ℕ) (v : XY) := v.1.2 * p^v.1.2

theorem clearing_bound (p : ℕ) (f : MvPolynomial XY K)
    (hd : ExpCardCondition (baseWeight p) f (2 * BuchiS8.A * p^21))
    (he : ExpCardCondition (energy p) f (43 * BuchiS8.A * p^21 / 27)) :
    ExpCardCondition (clearing p) f (BuchiS8.gamma * p^21) := by
  intro a ha
  have eq : Finsupp.weight (clearing p) a =
      Finsupp.weight (energy p) a + Finsupp.weight (baseWeight p) a := by
    simp only [Finsupp.weight_apply, Finsupp.sum, clearing, levelCost, Nat.add_mul,
      one_mul, smul_add, Finset.sum_add_distrib, energy, baseWeight]
  rw [eq]
  have h₁ := hd a ha
  have h₂ := he a ha
  unfold BuchiS8.gamma
  rw [Nat.mul_assoc] at h₁ h₂ ⊢
  omega

end
end Arithmetic.WittCoordinateVanishing.Buchi06
