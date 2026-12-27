import TraceFromRRDegree

open Polynomial MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} {n : ℕ} {l : ℝ}

def gramCost (l : ℝ) : ℝ :=
  (B:ℝ) * ((2*B*((B:ℝ)^2*l + (B+1) + B) + B) + (2*B*B+1)) + B*B

theorem gramCost_le (hl : 1 ≤ l) :
    gramCost l + (2*(B:ℝ)^2+1) ≤ (B:ℝ)^5*l := by
  have h : gramCost 1 + (2*(B:ℝ)^2+1) ≤ (B:ℝ)^5 := by
    unfold gramCost
    exact_mod_cast (by decide +kernel :
      B*((2*B*(B^2*1+(B+1)+B)+B)+(2*B*B+1))+B*B+(2*B^2+1) ≤ B^5)
  apply le_trans _ (mul_le_mul_of_nonneg_right h (zero_le_one.trans hl))
  unfold gramCost
  have ht := le_mul_of_one_le_right (show 0 ≤
    (B:ℝ)*((2*B*((B+1)+B)+B)+(2*B*B+1))+B*B+(2*B^2+1) by positivity) hl
  linarith only [ht]

/-- Unlike the later mixed trace pairing, this determinant has
algebraic-integer entries, so the common denominator remains one. -/
theorem gramControl (p : Fin n → Polynomial E) (hn : n ≤ B) (hl : 1 ≤ l)
    (hd : ∀ i, (p i).natDegree ≤ n-i.val)
    (hp : ∀ i, Controlled (p i) 1 B ((B:ℝ)^2*l)) :
    Controlled (planeGram p).det 1 (2*B^2) (gramCost l) := by
  let Y := 2*(B:ℝ)*((B:ℝ)^2*l + (B+1) + B) + B
  have ht : (n:ℝ) ≤ B := Nat.cast_le.mpr hn
  have hg (i j) : Controlled (planeGram p i j) 1 (2*B*B) Y := by
    have he : i.val+j.val ≤ 2*B := by omega
    have he' : ((i.val+j.val:ℕ):ℝ) ≤ 2*B := by exact_mod_cast he
    have h := Controlled.sum ((Nat.zero_le i.val).trans_lt i.isLt) _
      (fun t => powerControl _ (companionControl p (by positivity) hp) (i.val+j.val) t t)
    simp only [planeGram,Matrix.of_apply,Matrix.trace,Matrix.diag_apply]
    apply h.mono (Nat.mul_le_mul_right _ he)
    unfold Y
    gcongr
  refine ⟨gramDegree p hd hn,fun t => ?_⟩
  let M := overAA (planeGram p)
  have hh := detHouse M (fun i j => (hg i j).2)
    (fun i j => natDegree_map_le.trans (hg i j).1) t
  have he : M.det = (planeGram p).det.map E.val.toRingHom := by
    exact (RingHom.map_det (mapRingHom E.val.toRingHom) _).symm
  rw [he,one_pow,Fintype.card_fin] at hh
  apply hh.mono
  push_cast
  change (n:ℝ)*(Y+(2*B*B+1))+n*n ≤ (B:ℝ)*(Y+(2*B*B+1))+B*B
  unfold Y
  gcongr

#print axioms gramControl
#print axioms gramCost_le
end Buchi.S4.Window.NF.RR
