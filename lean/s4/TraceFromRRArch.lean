import Mathlib

open NumberField Module
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {E K I : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]

open scoped Classical in
private theorem fiberCard (σ : E →+* ℂ) :
    (Finset.univ.filter (fun τ : K →+* ℂ => τ.comp (algebraMap E K) = σ)).card =
      finrank E K := by
  let : Algebra E ℂ := σ.toAlgebra
  have : FiniteDimensional E K := Module.Finite.of_restrictScalars_finite ℚ E K
  let e : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ} ≃ (K →ₐ[E] ℂ) :=
    { toFun := fun τ => ⟨τ.val,fun x => DFunLike.congr_fun τ.property x⟩
      invFun := fun τ => ⟨τ.toRingHom,RingHom.ext (fun x => τ.commutes x)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype,Fintype.card_congr e,AlgHom.card]

private theorem archProd (x : I → E) :
    (∏ p : InfinitePlace E, (⨆ i, p (x i)) ^ p.mult) =
      ∏ σ : E →+* ℂ, ⨆ i, ‖σ (x i)‖ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun σ => ⨆ i, ‖σ (x i)‖)]
  have he (p : InfinitePlace E) (σ) (h : σ ∈ ({σ | InfinitePlace.mk σ = p} : Finset _)) :
      (⨆ i, ‖σ (x i)‖) = ⨆ i, p (x i) := by
    rw [← (Finset.mem_filter.mp h).2]
    rfl
  simp_rw [Finset.prod_congr rfl (he _), Finset.prod_const, InfinitePlace.card_filter_mk_eq]

/-- Repetitions of a complex embedding are counted by the relative degree. -/
theorem archTransfer (x : I → E) :
    (∏ p : InfinitePlace K, (⨆ i, p (algebraMap E K (x i))) ^ p.mult) =
      (∏ p : InfinitePlace E, (⨆ i, p (x i)) ^ p.mult) ^ finrank E K := by
  classical
  let r (τ : K →+* ℂ) := τ.comp (algebraMap E K)
  rw [archProd (fun i => algebraMap E K (x i)),archProd,← Finset.prod_pow,
    ← Finset.prod_fiberwise Finset.univ r]
  have he (σ : E →+* ℂ) (τ) (h : τ ∈ ({τ | r τ = σ} : Finset _)) :
      (⨆ i, ‖τ (algebraMap E K (x i))‖) = ⨆ i, ‖σ (x i)‖ := by
    rw [← (Finset.mem_filter.mp h).2]
    rfl
  simp_rw [Finset.prod_congr rfl (he _), Finset.prod_const, r, fiberCard]

#print axioms archTransfer
end Buchi.S4.Window.NF.RR
