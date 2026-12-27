import TransferPoly06
import Dehomogenize06

open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace Arithmetic.WittCoordinateVanishing.Buchi06
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

abbrev TransferRing (K : Type) [Field K] := MvPolynomial Pos (MvPolynomial XY K)

variable {L : Type} [Field L] [Algebra K L] (σ : TransferRing K →+* L)
    (hs : (σ.comp C).comp C = algebraMap K L)

include hs in
theorem transfer_x (p : ℕ) [Fact p.Prime] (f : MvPolynomial XY K) :
    σ (C f) = ev K (depInProof 2 22) (fun i => WittVector.map (σ.comp C)
      (aevalIdentity p (depInProof 2 22) K i)) f := by
  suffices σ.comp C = (ev K (depInProof 2 22) (fun i => WittVector.map (σ.comp C)
      (aevalIdentity p (depInProof 2 22) K i))).toRingHom from DFunLike.congr_fun this f
  apply MvPolynomial.ringHom_ext
  · intro a
    simpa [ev] using DFunLike.congr_fun hs a
  · intro i
    simp [ev, WittVector.map_coeff, aevalIdentity, i.2]
    rfl

include hs in
theorem transfer_dehom (z : WittVector p K) (F : MvPolynomial Pos K) :
    σ (C (dehom z F)) = ev K (depInProof 3 22)
      (chart (WittVector.map (σ.comp C) (WittVector.map C z)) (fun i =>
        WittVector.map (σ.comp C) (aevalIdentity p (depInProof 2 22) K i))) F := by
  let ψ := σ.comp C
  let Z := WittVector.map (C : K →+* MvPolynomial XY K) z
  let x := aevalIdentity p (depInProof 2 22) K
  suffices ψ.comp (dehom z).toRingHom = (ev K (depInProof 3 22)
      (chart (WittVector.map ψ Z) (fun i => WittVector.map ψ (x i)))).toRingHom from
    DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro a
    simpa [dehom,ev,ψ] using DFunLike.congr_fun hs a
  · intro i
    change ψ (ev K (depInProof 3 22) (chart Z x) (X i)) = ev K _ _ (X i)
    rw [ev,ev,aeval_X,aeval_X,← WittVector.map_coeff]
    congr 2
    rcases i with ⟨⟨j,n⟩,hn⟩
    change WittVector.map ψ (chart Z x j) = chart (WittVector.map ψ Z)
      (fun i => WittVector.map ψ (x i)) j
    induction j using Fin.lastCases with
    | last => rw [show Fin.last 2 = (2 : Fin 3) from rfl,chart_last,chart_last]
    | cast i => rw [chart_first,chart_first,map_mul]

theorem transfer_monomial (p : ℕ) [Fact p.Prime] (J : Pos →₀ ℕ) :
    σ (monomial J 1) = ev K (depInProof 3 22) (fun i => WittVector.map σ
      (aevalIdentity p (depInProof 3 22) (MvPolynomial XY K) i)) (monomial J 1) := by
  rw [ev, aeval_monomial,map_one (algebraMap K L),one_mul,monomial_eq,map_one C,one_mul,
    Finsupp.prod,Finsupp.prod,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow,WittVector.map_coeff,aevalIdentity,WittVector.coeff_mk,dite_eq_left i.2]
  rfl

end
end Arithmetic.WittCoordinateVanishing.Buchi06
