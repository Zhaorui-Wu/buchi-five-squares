import PlaneBalance
import FourBranchPlane

open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
namespace Buchi.S2
namespace PlaneBalance

variable {K ι : Type} [Field K] [DecidableEq K] {W : Affine K}

/-- Package weighted intersections without any distinctness assumption. -/
theorem collected (s : Finset ι) (n : ι → ℕ) (q : ι → W.Point)
    (hq : ∀ i, n i ≠ 0 → q i ≠ 0) :
    ∃ D : Multiset W.Point, 0 ∉ D ∧ D.card = ∑ i ∈ s, n i ∧
      places D = ∏ i ∈ s, pointIdeal (q i) ^ n i ∧ D.sum = ∑ i ∈ s, n i • q i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [places]⟩
  | @insert i s hi ih =>
    obtain ⟨D,hz,hc,hp,hs⟩ := ih
    refine ⟨Multiset.replicate (n i) (q i) + D, ?_, ?_, ?_, ?_⟩
    · rw [Multiset.mem_add]
      by_cases hn : n i = 0
      · simp [hn,hz]
      simp [hz, Multiset.mem_replicate, Ne.symm (hq i hn)]
    · simp [hc,hi]
    · unfold places at hp ⊢
      simp [Multiset.map_replicate,hp,hi]
    · simp [hs,hi]

theorem zero_sum [Fintype ι] (n : ι → ℕ) (q : ι → W.Point)
    (hq : ∀ i, n i ≠ 0 → q i ≠ 0) (k : ℕ) {T : W.Point} (ht : T ≠ 0)
    (f : W.CoordinateRing) (hf : f ≠ 0)
    (hd : (Algebra.norm (Polynomial K) f).natDegree ≤ k + ∑ i, n i)
    (hm : f ∈ pointIdeal T ^ k * ∏ i, pointIdeal (q i) ^ n i) :
    ∑ i, n i • q i = k • (-T) := by
  obtain ⟨D,hz,hc,hp,hs⟩ := collected Finset.univ n q hq
  have he : (Multiset.replicate k T + D).sum = 0 := by
    apply balanced _ _ f hf
    · unfold places at hp ⊢
      simpa [Multiset.map_replicate,hp] using hm
    · simpa [hc] using hd
    · simp [hz, Multiset.mem_replicate, Ne.symm ht]
  rw [Multiset.sum_add, Multiset.sum_replicate,hs,add_comm] at he
  rwa [smul_neg,← add_eq_zero_iff_eq_neg]

end PlaneBalance
namespace FourBranch
open FourContacts PlaneBalance

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
  (P : ι → FourBranch K)

theorem intersection_count (hm : Degree P (degree P)) (hq : MinorBound P)
    (hw : ∀ i, (P i).w ≠ 0) (a b c d : Mark)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1) :
    ∑ i, intersection P a b c d i = 3 * (degree P - ∑ i, contact P a b c d i) := by
  have e (i : ι) :
      intersection P a b c d i = mult P i + ((P i).score a b c d : ℤ) -
        3 * contact P a b c d i := by
    rw [intersection,cubic_order P hm hq hw a b c d hab hac had hbc hbd hcd]
    unfold score contact
    push_cast
    ring
  simp only [e, Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    total_score P hm _ _ _ _ hab hac had hbc hbd hcd]
  unfold degree
  ring

variable [DecidableEq K] {W : Affine K}

/-- Vanishing test for the norm of the plane eliminant. The first factor
accounts for the projection center on the four-coordinate curve. -/
def PlaneCut (a b c d : Mark) (q : ι → W.Point) (T : W.Point) : Prop :=
  let k := (degree P - ∑ i, contact P a b c d i).toNat
  ∃ f : W.CoordinateRing, f ≠ 0 ∧ (Algebra.norm (Polynomial K) f).natDegree ≤ 4 * k ∧
    f ∈ pointIdeal (signed T a b c d) ^ k *
      ∏ i, pointIdeal (q i) ^ (intersection P a b c d i).toNat

theorem PlaneCut.planeSum (hm : Degree P (degree P)) (hq : MinorBound P)
    (hw : ∀ i, (P i).w ≠ 0) (a b c d : Mark)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1)
    {q : ι → W.Point} {T : W.Point} (ht : T ≠ 0)
    (hn : ∀ i, intersection P a b c d i ≠ 0 → q i ≠ 0)
    (hf : PlaneCut P a b c d q T) : PlaneSum P a b c d q T := by
  let n := fun i => (intersection P a b c d i).toNat
  let k := degree P - ∑ i, contact P a b c d i
  have hn' (i : ι) : (n i : ℤ) = intersection P a b c d i := by simp [n,intersection]
  have hs : ((∑ i, n i : ℕ) : ℤ) = 3 * k := by
    rw [Nat.cast_sum]
    simp_rw [hn']
    exact intersection_count P hm hq hw a b c d hab hac had hbc hbd hcd
  have hk : (k.toNat : ℤ) = k := by omega
  have hc : 4 * k.toNat = k.toNat + ∑ i, n i := by omega
  obtain ⟨f,h0,hd,he⟩ := hf
  have ht' : signed T a b c d ≠ 0 := by
    unfold signed parity
    split <;> simp [ht]
  have aux (i : ι) (h : n i ≠ 0) := hn i (by rw [← hn']; exact_mod_cast h)
  have goal := zero_sum n q aux k.toNat ht' f h0 (hd.trans hc.le) he
  change ∑ i, intersection P a b c d i • q i = k • (-signed T a b c d)
  rw [← hk,natCast_zsmul,← goal]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hn' i,natCast_zsmul]

#print axioms PlaneCut.planeSum
end FourBranch
end Buchi.S2
