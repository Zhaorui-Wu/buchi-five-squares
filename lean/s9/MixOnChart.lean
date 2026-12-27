import ScaleSpecialize

open scoped Polynomial
open MvPolynomial
namespace Buchi.S9
noncomputable section

variable {k E D K L J : Type} [Field k] [Field E] [Field D] [Field L] [Field K]
  [Algebra k E] [Algebra E D] [Algebra k D] [IsScalarTower k E D]
  [Algebra k K] [Algebra D L] [Algebra k L] [IsScalarTower k D L]
  {p : ℕ} [Fact p.Prime] [Fintype J] {c : k[X][X]} {f : J → (Slots k 21)[X]}

def rowUnit (p : ℕ) (t : D) (l : Option (Fin 21)) :=
  t^(l.elim 0 (fun _ => p^21)) * t^(secondE*p^21)

structure OnChart (p : ℕ) (x v : E) (t : D) (ι : K →ₐ[k] L)
    (φ : SecondSlots K →+* MvPolynomial (Fin 21) L) : Prop where
  hc : ∀ r, φ (C r) = C (ι r)
  hz : φ (X none) = C (algebraMap D L t)
  hv : φ (X (some none)) = C (algebraMap D L (t^(p^21) * algebraMap E D v))
  hx : φ (X (some (some none))) = C (algebraMap D L (t * algebraMap E D x))
  hZ : ∀ i, φ (X (some (some (some i)))) = X i

variable {x v : E} {t : D} {ι : K →ₐ[k] L} {φ : SecondSlots K →+* MvPolynomial (Fin 21) L}

set_option maxHeartbeats 600000 in
theorem OnChart.evaluate (h : OnChart p x v t ι φ) (ht : t ≠ 0)
    (a : SecondData p c f) (N : Option (Fin 21) × J → K)
    {W : Type} [Field W] (g : L →+* W) (z u : Fin 21 → W) (l : Option (Fin 21)) :
    eval₂Hom ((eval₂Hom g z).comp φ) u (mixRow p a.Q N l) =
      ∑ j, g (ι (N (l,j)) * algebraMap D L (rowUnit p t l)) *
        eval₂Hom (g.comp (algebraMap D L)) (addY p z u) (baseY p (algebraMap E D) t⁻¹
          (curveValue (Polynomial.aeval (R := k) x).toRingHom v (f j))) := by
  let α := g.comp (algebraMap D L)
  let β := α.comp (algebraMap E D)
  let ψ := ((eval₂Hom g z).comp φ).comp (MvPolynomial.map (algebraMap k K))
  have hc (r : k) : ψ (C r) = β (algebraMap k E r) := by
    simp [ψ,β,α,h.hc,←  IsScalarTower.algebraMap_apply k E D,← IsScalarTower.algebraMap_apply k D L]
  have hz : ψ (X none) = α t := by simp [ψ,α,h.hz]
  have hv : ψ (X (some none)) = α t ^ (p^21) * β v := by simp [ψ,α,β,h.hv]
  have hx : ψ (X (some (some none))) = α t * β x := by simp [ψ,α,β,h.hx]
  have hZ (i) : ψ (X (some (some (some i)))) = z i := by simp [ψ,h.hZ]
  have hα := (map_ne_zero_iff α α.injective).mpr ht
  rw [mixRow,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have eq := scale_specialize p x v β (α t) hα z u (f j) (a.Q j)
    (a.hq j) (a.hflat j) ψ hc hz hv hx hZ
  rw [map_mul, eval₂Hom_C, eval_baseY, map_inv₀]
  have hm : eval₂Hom ((eval₂Hom g z).comp φ) u (MvPolynomial.map
      (MvPolynomial.map (algebraMap k K)) (a.Q j)) = eval₂Hom ψ u (a.Q j) := by
    simp only [coe_eval₂Hom, eval₂_map,ψ]
  rw [hm, eq]
  simp only [RingHom.comp_apply,map_mul,map_pow,h.hc,h.hz,eval₂Hom_C,
    rowUnit,β,α,mul_assoc]

#print axioms OnChart.evaluate
end
end Buchi.S9
