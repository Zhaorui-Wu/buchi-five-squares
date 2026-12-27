import TraceFromRRRows
import TraceFromRRDescent

open PowerSeries (coeff)
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K E I : Type} [Field K] [Field E] [Algebra E K] {m n : ℕ}

def Row.conj (r : Row K) (σ : K ≃ₐ[E] K) : Row K :=
  ⟨r.origin.map σ,r.e,r.order,PowerSeries.map σ.toRingEquiv.toRingHom r.ordinate⟩

theorem Row.conj_coeff (r : Row K) (σ : K ≃ₐ[E] K) (c : Fin n × Fin (m+1)) :
    coeff (r.conj σ).order ((r.conj σ).term c) = σ (coeff r.order (r.term c)) := by
  change _ = σ.toRingEquiv.toRingHom _
  rw [← PowerSeries.coeff_map]
  unfold Row.term Row.abscissa Row.shift Row.conj
  cases r.origin <;> simp

/-- A row family closed under conjugating the branch parameters yields
a stable solution space. The indexing need not be free of repetitions. -/
def Closed (E : Type) [Field E] [Algebra E K] (r : I → Row K) : Prop :=
  ∀ σ : K ≃ₐ[E] K, ∀ i, ∃ j, r i = (r j).conj σ

theorem system_stable {r : I → Row K} (hc : Closed E r) :
    Stable E (system n m r) := by
  intro σ x hx
  funext i
  obtain ⟨j,hij⟩ := hc σ i
  have he := congrArg σ (congrFun hx j)
  simp only [Matrix.mulVec,dotProduct,system,Matrix.of_apply,Pi.zero_apply,
    Function.comp_apply,map_sum,map_mul,map_zero] at he ⊢
  simp only [hij,Row.conj_coeff]
  exact he

#print axioms system_stable
end Buchi.S4.Window.NF.RR
