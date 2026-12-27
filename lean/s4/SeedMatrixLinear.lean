import SeedMatrix
import TraceFromRRSection

open Module Polynomial
open Buchi.S4.Window.NF
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} {n : ℕ} {K F : Type}
  [Field K] [Algebra (Polynomial AA) K] [IsFractionRing (Polynomial AA) K]
  [Field F] [Algebra AA F] [Algebra (Polynomial AA) F] [Algebra K F]
  [IsScalarTower (Polynomial AA) K F]

private theorem coefficient_test (K : Type) [Field K] [Algebra (Polynomial AA) K]
    [IsFractionRing (Polynomial AA) K]
    (V : Matrix (Fin n) (Fin n) (Polynomial E))
    (W : Fin 6 → Matrix (Fin n) (Fin n) (Polynomial E)) (c : Fin 6 → AA) :
    (toBase E K).mapMatrix V =
      ∑ i, algebraMap (Polynomial AA) K (C (c i)) • (toBase E K).mapMatrix (W i) ↔
      ∀ j k t, (((V j k).coeff t) : AA) = ∑ i, c i * (((W i j k).coeff t) : AA) := by
  rw [← Matrix.ext_iff]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro k
  have hmap (p : Polynomial E) : mapRingHom E.val.toRingHom p = p.map E.val.toRingHom := rfl
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,toBase,RingHom.comp_apply,hmap]
  have h (P Q : Polynomial AA) : algebraMap (Polynomial AA) K P =
      algebraMap (Polynomial AA) K Q ↔ ∀ t, P.coeff t = Q.coeff t :=
    (IsFractionRing.injective (Polynomial AA) K).eq_iff.trans Polynomial.ext_iff
  simp only [← map_mul (algebraMap (Polynomial AA) K),← map_sum (algebraMap (Polynomial AA) K),
    h,finsetSum_coeff,coeff_C_mul,coeff_map]
  rfl

theorem seed_matrix_linear {a d Y : F} {X : Fin 6 → F}
    (hn : 0 < n) (v : Basis (Fin n) K F)
    (hev : ∀ p, algebraMap (Polynomial AA) F p = Polynomial.aeval a p)
    (V : Matrix (Fin n) (Fin n) (Polynomial E))
    (W : Fin 6 → Matrix (Fin n) (Fin n) (Polynomial E))
    (hd : d ≠ 0)
    (hV : (toBase E K).mapMatrix V = Algebra.leftMulMatrix v (d * Y))
    (hW : ∀ i, (toBase E K).mapMatrix (W i) = Algebra.leftMulMatrix v (d * X i))
    (c : Fin 6 → AA) :
    Y = ∑ i, c i • X i ↔
      ∀ j k t, (((V j k).coeff t) : AA) = ∑ i, c i * (((W i j k).coeff t) : AA) := by
  rw [← coefficient_test K V W c,hV]
  have h (i : Fin 6) :
      algebraMap (Polynomial AA) K (C (c i)) • (toBase E K).mapMatrix (W i) =
        Algebra.leftMulMatrix v (d * (c i • X i)) := by
    rw [hW,← map_smul (Algebra.leftMulMatrix v),Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply,hev,aeval_C,Algebra.smul_def,mul_left_comm]
  simp_rw [h,← map_sum,← Finset.mul_sum]
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hinj : Function.Injective (Algebra.leftMulMatrix v) :=
    (Algebra.leftMulMatrix v).injective
  rw [hinj.eq_iff,mul_right_inj' hd]

end
end Buchi.S4
