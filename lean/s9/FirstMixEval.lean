import FirstScaleEval
import FirstChart
import FirstData

open scoped Polynomial
open MvPolynomial
namespace Buchi.S9
noncomputable section
variable {k E D K L J : Type} [Field k] [Field E] [Field D] [Field L] [Field K]
  [Algebra k E] [Algebra E D] [Algebra k D] [IsScalarTower k E D]
  [Algebra k K] [Algebra D L] [Algebra k L] [IsScalarTower k D L]
  {p : ℕ} [Fact p.Prime] [Fintype J] {f : MvPolynomial (Increments 21) k}
  {α : J → Increments 21 →₀ ℕ}

def firstUnit (p : ℕ) (t : D) (l : Option (Fin 21)) :=
  t^(l.elim 0 (fun _ => (firstG - 44 * BuchiS8.A) * p^21)) * t^(44 * BuchiS8.A * p^21)

set_option maxHeartbeats 600000 in
theorem first_evaluate (Q : J → MvPolynomial (Fin 21) (BoxSlots k 21))
    (hq : ∀ j, ∀ b ∈ (Q j).support, ∀ i ∈ ((Q j).coeff b).support,
      Finsupp.weight (hWeight p) i + Finsupp.weight (rawSide p) b = 44 * BuchiS8.A * p^21)
    (hflat : ∀ (j : J) (b : Fin 21 →₀ ℕ), flattenPair k 21 ((Q j).coeff b) =
      (Iterated.twice k 21 p f).coeff (Iterated.jointIndex (α j) b))
    (r : (Slots k 21)[X] →+* E) (hr : r.comp (firstGround k) = algebraMap k E)
    (t : D) (ht : t ≠ 0) (ι : K →ₐ[k] L) (N : Option (Fin 21) × J → K)
    {W : Type} [Field W] (g : L →+* W) (z u : Fin 21 → W) (l : Option (Fin 21)) :
    eval₂Hom ((eval₂Hom g z).comp (firstChartMap p r t ι)) u (firstMixRow p Q N l) =
      ∑ j, g (ι (N (l,j)) * algebraMap D L (firstUnit p t l)) *
        eval₂Hom (g.comp (algebraMap D L)) (addY p z u) (baseY p (algebraMap E D) t⁻¹
          (MvPolynomial.map r ((pairShift k 21 p f).coeff (α j)))) := by
  let φ := (eval₂Hom g z).comp (firstChartMap p r t ι)
  let γ := g.comp (algebraMap D L)
  have he : φ.comp (MvPolynomial.map (algebraMap k K)) = (eval₂Hom γ z).comp
      (firstPoint p r t) := by
    apply RingHom.ext
    intro b
    simp only [φ,RingHom.comp_apply,firstChartMap_map p r t ι hr,coe_eval₂Hom,eval₂_map,γ]
  rw [firstMixRow,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hm : eval₂Hom φ u (MvPolynomial.map (MvPolynomial.map (algebraMap k K)) (Q j)) =
      eval₂Hom ((eval₂Hom γ z).comp (firstPoint p r t)) u (Q j) := by
    rw [← he]
    simp only [coe_eval₂Hom,eval₂_map]
  rw [map_mul,eval₂Hom_C,hm,first_scale_eval p r t ht γ z u f (α j) _ (hq j) (hflat j)]
  simp only [RingHom.comp_apply,map_mul,map_pow,firstChartMap_C,firstChartMap_z,
    eval₂Hom_C,firstUnit,γ,mul_assoc]

#print axioms first_evaluate
end
end Buchi.S9
