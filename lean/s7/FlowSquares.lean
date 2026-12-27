import FlowLeibniz

open MvPolynomial
open scoped Ring
namespace Buchi.S7
noncomputable section

/-- T, S, and the five independent roots, in that order. -/
abbrev FlowVar := Option (Option (Fin 5))
def positive : Finset (Fin 5) := Finset.univ.erase 0

variable (R : Type) [CommRing R]

def rootVar (i : Fin 5) : MvPolynomial FlowVar R := X (some (some i))

def velocity : FlowVar → MvPolynomial FlowVar R
  | none => 0
  | some none => ∏ j ∈ positive, rootVar R j
  | some (some i) => C ((2 : R)⁻¹ʳ * i.val) * ∏ j ∈ positive.erase i, rootVar R j

def flowD : Derivation R (MvPolynomial FlowVar R) (MvPolynomial FlowVar R) :=
  mkDerivation R (velocity R)

@[simp] theorem flowD_X (j : FlowVar) : flowD R (X j) = velocity R j :=
  mkDerivation_X _ _ _

theorem flowD_T : flowD R (X none) = 0 := by simp [velocity]

theorem flowD_S : flowD R (X (some none)) = ∏ j ∈ positive, rootVar R j := by
  rw [flowD_X,velocity]

theorem flowD_Y (i : Fin 5) : flowD R (rootVar R i) =
    C ((2 : R)⁻¹ʳ * i.val) * ∏ j ∈ positive.erase i, rootVar R j := by
  rw [rootVar,flowD_X,velocity]

theorem flowD_Y_zero : flowD R (rootVar R 0) = 0 := by simp [flowD_Y]

theorem flowD_square (hu : IsUnit (2 : R)) (i : Fin 5) :
    flowD R (rootVar R i ^ 2) = C (i.val : R) * flowD R (X (some none)) := by
  rw [pow_two,Derivation.leibniz,smul_eq_mul,flowD_Y,flowD_S,← two_mul]
  by_cases hi : i = 0
  · simp [hi]
  have hm : i ∈ positive := Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase positive (rootVar R) hm]
  have hc : 2 * C ((2 : R)⁻¹ʳ * i.val) = C (σ := FlowVar) (i.val : R) := by
    simpa only [map_mul,map_ofNat] using
      congrArg (C (σ := FlowVar)) (Ring.mul_inverse_cancel_left _ (i.val : R) hu)
  calc
    _ = (2 * C ((2 : R)⁻¹ʳ * i.val)) * (rootVar R i *
        ∏ j ∈ positive.erase i, rootVar R j) := by ac_rfl
    _ = _ := by rw [hc]

def discrepancy (i : Fin 5) : MvPolynomial FlowVar R :=
  X none + C (i.val : R) * X (some none) + C ((i.val : R)^2) - rootVar R i ^ 2

theorem flowD_discrepancy (hu : IsUnit (2 : R)) (i : Fin 5) :
    flowD R (discrepancy R i) = 0 := by
  rw [discrepancy,map_sub,map_add,map_add,flowD_T,Derivation.leibniz,
    derivation_C,derivation_C,flowD_square R hu]
  simp

variable {R}

def flowPoint (T S : R) (Y : Fin 5 → R) : FlowVar → R
  | none => T
  | some none => S
  | some (some i) => Y i

def flowAt (T S : R) (Y : Fin 5 → R) (t : R) (j : FlowVar) : R :=
  flow (flowD R) (eval (flowPoint T S Y)) 21 t (X j)

def flowMark (T S : R) (i : Fin 5) : R := T + i.val*S + (i.val : R)^2

/-- Exact conservation before imposing any of the square equations. -/
theorem flow_squares (T S : R) (Y : Fin 5 → R) (t : R)
    (hu : ∀ m ≤ 21, IsUnit (m.factorial : R)) (ht : t^22 = 0) (i : Fin 5) :
    flowMark T (flowAt T S Y t (some none)) i =
      flowAt T S Y t (some (some i)) ^ 2 + (flowMark T S i - Y i ^ 2) := by
  have h2 : IsUnit (2 : R) := by simpa [Nat.factorial] using hu 2 (by decide)
  let φ := eval (flowPoint T S Y)
  have he : X none + C (i.val : R) * X (some none) + C ((i.val : R)^2) =
      rootVar R i ^ 2 + discrepancy R i := by rw [discrepancy,add_sub_cancel]
  apply_fun flow (flowD R) φ 21 t at he
  rw [flow_add,flow_add,flow_add,flow_fixed _ _ _ _ (flowD_T R),
    flow_mul _ _ _ _ hu ht,flow_fixed _ _ _ _ (derivation_C _ _),
    flow_fixed _ _ _ _ (derivation_C _ _),
    flow_fixed _ _ _ _ (flowD_discrepancy R h2 i),pow_two (rootVar R i),
    flow_mul _ _ _ _ hu ht,← pow_two] at he
  simpa only [φ,flowMark,flowAt,discrepancy,rootVar,map_sub,map_add,map_mul,map_pow,
    eval_C,eval_X,flowPoint] using he

#print axioms flowD_discrepancy
#print axioms flow_squares
end
end Buchi.S7
