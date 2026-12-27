import ParamRelationMatrix
import TraceFromRRSection

open Module Polynomial
open Buchi.S4.Window.NF
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S3.Param
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {I : Type} [Fintype I] {n : ℕ} {K F : Type}
  [Field K] [Algebra (Polynomial AA) K] [IsFractionRing (Polynomial AA) K]
  [Field F] [Algebra AA F] [Algebra (Polynomial AA) F] [Algebra K F]
  [IsScalarTower (Polynomial AA) K F]

def intBase (K : Type) [Field K] [Algebra (Polynomial AA) K] : Polynomial ℤ →+* K :=
  (algebraMap (Polynomial AA) K).comp (mapRingHom (algebraMap ℤ AA))

private theorem coefficient_test (K : Type) [Field K] [Algebra (Polynomial AA) K]
    [IsFractionRing (Polynomial AA) K]
    (V : Matrix (Fin n) (Fin n) (Polynomial ℤ))
    (W : I → Matrix (Fin n) (Fin n) (Polynomial ℤ)) (c : I → AA) :
    (intBase K).mapMatrix V =
      ∑ i, algebraMap (Polynomial AA) K (C (c i)) • (intBase K).mapMatrix (W i) ↔
      ∀ j k t, (((V j k).coeff t) : AA) = ∑ i, c i * (((W i j k).coeff t) : AA) := by
  rw [← Matrix.ext_iff]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro k
  have hmap (p : Polynomial ℤ) : mapRingHom (algebraMap ℤ AA) p = p.map (algebraMap ℤ AA) := rfl
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,intBase,RingHom.comp_apply,hmap]
  have h (P Q : Polynomial AA) : algebraMap (Polynomial AA) K P =
      algebraMap (Polynomial AA) K Q ↔ ∀ t, P.coeff t = Q.coeff t :=
    (IsFractionRing.injective (Polynomial AA) K).eq_iff.trans Polynomial.ext_iff
  simp only [← map_mul (algebraMap (Polynomial AA) K),← map_sum (algebraMap (Polynomial AA) K),
    h,finsetSum_coeff,coeff_C_mul,coeff_map]
  simp

theorem relation_linear {a d Y : F} {X : I → F}
    (hn : 0 < n) (v : Basis (Fin n) K F)
    (hev : ∀ p, algebraMap (Polynomial AA) F p = Polynomial.aeval a p)
    (V : Matrix (Fin n) (Fin n) (Polynomial ℤ))
    (W : I → Matrix (Fin n) (Fin n) (Polynomial ℤ))
    (hd : d ≠ 0)
    (hV : (intBase K).mapMatrix V = Algebra.leftMulMatrix v (d * Y))
    (hW : ∀ i, (intBase K).mapMatrix (W i) = Algebra.leftMulMatrix v (d * X i))
    (c : I → AA) :
    Y = ∑ i, c i • X i ↔
      ∀ j k t, (((V j k).coeff t) : AA) = ∑ i, c i * (((W i j k).coeff t) : AA) := by
  rw [← coefficient_test K V W c,hV]
  have h (i : I) :
      algebraMap (Polynomial AA) K (C (c i)) • (intBase K).mapMatrix (W i) =
        Algebra.leftMulMatrix v (d * (c i • X i)) := by
    rw [hW,← map_smul (Algebra.leftMulMatrix v),Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply,hev,aeval_C,Algebra.smul_def,mul_left_comm]
  simp_rw [h,← map_sum,← Finset.mul_sum]
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hinj : Function.Injective (Algebra.leftMulMatrix v) :=
    (Algebra.leftMulMatrix v).injective
  rw [hinj.eq_iff,mul_right_inj' hd]

end
end Buchi.S3.Param
