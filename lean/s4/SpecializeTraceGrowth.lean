import SpecializeTracePower
import SpecializeTrace
open Polynomial NumberField Module MordellPlaneCurves.AbcStatement
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} {n k r d e : ℕ} {Y Z : ℝ}

/-- Simultaneous bounds in the polynomial variable and in the coefficient field. -/
def Controlled (p : Polynomial E) (d k : ℕ) (Y : ℝ) : Prop :=
  p.natDegree ≤ k ∧ PolyHouse (p.map E.val.toRingHom) d Y

variable {p q : Polynomial E}

theorem Controlled.mul (hp : Controlled p d k Y) (hq : Controlled q e r Z) :
    Controlled (p*q) (d*e) (k+r) (Y+Z+(k+1)) := by
  refine ⟨natDegree_mul_le_of_le hp.1 hq.1,?_⟩
  rw [Polynomial.map_mul]
  exact hp.2.mul hq.2 (natDegree_map_le.trans hp.1)

theorem Controlled.sum (hn : 0 < n) (f : Fin n → Polynomial E)
    (hf : ∀ i, Controlled (f i) d k Y) :
    Controlled (∑ i, f i) d k (Y+n) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ (fun i _ => (hf i).1),?_⟩
  rw [Polynomial.map_sum]
  apply PolyHouse.sum ⟨⟨0,hn⟩,Finset.mem_univ _⟩ _ (fun i _ => (hf i).2) (Nat.cast_nonneg _)
  rw [Finset.card_univ,Fintype.card_fin]
  linarith [Real.add_one_le_exp (n:ℝ)]

theorem Controlled.mono (hp : Controlled p d k Y) (hkr : k ≤ r) (hYZ : Y ≤ Z) :
    Controlled p d r Z :=
  ⟨hp.1.trans hkr,fun i => (hp.2 i).mono hYZ⟩

theorem Controlled.zero (hy : 0 ≤ Y) : Controlled (0 : Polynomial E) 1 k Y := by
  refine ⟨by simp,fun i => ?_⟩
  rw [Polynomial.map_zero,coeff_zero]
  exact ⟨by decide,by simpa using Real.one_le_exp_iff.mpr hy,
    by simp [isIntegral_zero],fun _ => by simp [le_of_lt (Real.exp_pos Y)]⟩

theorem Controlled.one (hy : 0 ≤ Y) : Controlled (1 : Polynomial E) 1 k Y := by
  refine ⟨by simp,fun i => ?_⟩
  rw [Polynomial.map_one,coeff_one]
  have h : House 1 1 Y := ⟨Nat.one_pos,by simpa using Real.one_le_exp_iff.mpr hy,
    by simp [isIntegral_one],fun _ => by simpa using Real.one_le_exp_iff.mpr hy⟩
  split
  · exact h
  · exact h.zeroLike

theorem companionControl (p : Fin n → Polynomial E) (hy : 0 ≤ Y)
    (hp : ∀ i, Controlled (p i) 1 k Y) (i j : Fin n) :
    Controlled (planeCompanion p i j) 1 k Y := by
  rw [planeCompanion,Matrix.of_apply]
  split_ifs
  · refine ⟨by simpa using (hp i).1,?_⟩
    rw [Polynomial.map_neg]
    exact (hp i).2.neg
  · exact Controlled.one hy
  · exact Controlled.zero hy

/-- Height growth is linear in the exponent. At each multiplication
only the new factor's degree enters the convolution cost. -/
theorem powerControl (M : Matrix (Fin n) (Fin n) (Polynomial E))
    (h : ∀ i j, Controlled (M i j) 1 k Y) (t : ℕ) (i j : Fin n) :
    Controlled ((M^t) i j) 1 (t*k) (t*(Y+(k+1)+n)) := by
  induction t generalizing i with
  | zero =>
    rw [pow_zero,Matrix.one_apply,Nat.cast_zero,zero_mul,zero_mul]
    split
    · exact Controlled.one le_rfl
    · exact Controlled.zero le_rfl
  | succ t ih =>
    rw [pow_succ',Matrix.mul_apply]
    have g := Controlled.sum (Nat.zero_le i.val |>.trans_lt i.isLt) _
      (fun u => (h i u).mul (ih u))
    rw [one_mul] at g
    rw [Nat.succ_mul,add_comm (t*k),Nat.cast_succ]
    convert g using 1
    ring

#print axioms powerControl
end Buchi.S4.Window.NF
