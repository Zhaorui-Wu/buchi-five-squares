import RadicalVMonic
import RadicalVDegree
import RadicalVEval
import RadicalVMass

/-! §2: the projection polynomial in the coordinates (Y₀, Y₁, Z).
Use V_projection for the window equations, V_monic and V_ne after arbitrary
specialization of the first two coordinates, V_bounds for elimination budgets. -/

namespace Buchi.S2.Radical

theorem V_bounds {t U : ℕ} (ht : 1 ≤ t) (hu : t ≤ U) :
    (V t).totalDegree ≤ 8 ∧ coeffMass (V t) ≤ (1+17*(U:ℝ)^4)^8 :=
  ⟨V_degree t, V_mass ht hu⟩

#print axioms sign_product
#print axioms V_projection
#print axioms V_monic
#print axioms V_bounds
end Buchi.S2.Radical
