import TraceFromRRVanishing
import TraceFromRRMark

open Module MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} [NumberField E]
  {L I : Type} [Field L] [NumberField L] [Algebra E L] [IsGalois E L] [Fintype I]
  {m n : ℕ} {l : ℝ}

theorem finite_order {e d : ℕ} (he : e ≤ B) (hd : d ≤ 2*B^2) :
    e*d ≤ 6*B^3 :=
  (Nat.mul_le_mul he hd).trans (by decide +kernel)

theorem infinity_order {e d a : ℕ} (he : e ≤ B) (hm : m = 4*B^2+8) (hn : n ≤ B) :
    e*(m+n-d)-a ≤ 6*B^3 := by
  exact (Nat.sub_le _ _).trans ((Nat.mul_le_mul he ((Nat.sub_le _ _).trans
    (Nat.add_le_add hm.le hn))).trans (by decide +kernel))

/-- Select an E-rational numerator with all specified branch vanishing
orders, outside a lower-dimensional space W. -/
theorem chooseOnBranches (r : I → Row L) (hm : m = 4*B^2+8) (hn : n ≤ B) (hl : 1 ≤ l)
    (hr : ∀ i, (r i).Bounded l) (hs : Closed E r)
    (W : Submodule L (Fin n × Fin (m+1) → L))
    (hd : finrank L W < finrank L (solutions (system n m (below r)))) :
    ∃ N : Fin n → Polynomial E, NumeratorData N l ∧
      (∀ i, PowerSeries.X ^ (r i).order ∣ (r i).expand m N) ∧ coeffVector L m N ∉ W := by
  obtain ⟨N,hN,hk,hw⟩ := chooseNumerator (system n m (below r)) hm hn hl
    (system_height _ hn hm hl (below_bounded hr)) (system_stable (below_closed hs)) W hd
  exact ⟨N,hN,(below_kernel _ _).mp hk,hw⟩

#print axioms finite_order
#print axioms infinity_order
#print axioms chooseOnBranches
end Buchi.S4.Window.NF.RR
