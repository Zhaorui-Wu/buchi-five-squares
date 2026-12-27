import FreeSquareDescent
import ContactComposition
import RawReindex

open MvPolynomial WittVector Buchi.S6 Buchi.S9
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
namespace Buchi.S7
noncomputable section
variable {k R : Type} [Field k] [CommRing R] {p : ℕ} [Fact p.Prime]

/-- The two-axis square test can be evaluated at any pair of truncated vectors. -/
theorem squareChange_specialize {c : ℕ} {i : Fin 5} {f : MvPolynomial XY k}
    (h : X baseG ^ c ∣ squareChange k p i f) (φ : k →+* R)
    (G S : TruncatedWittVector p 22 R) :
    G.coeff 0 ^ c ∣ slotPoint φ
      (G^2-(i.val : TruncatedWittVector p 22 R)*S-(i.val : TruncatedWittVector p 22 R)^2) S
      (rename slotEquiv f) := by
  let ψ := (slotPoint φ G S).comp (rename slotEquiv).toRingHom
  have hx (A : TruncatedWittVector p 22 R) (v : XY) :
      ((slotPoint φ A S).comp (rename slotEquiv).toRingHom) (X v) =
      (if (slotEquiv v).1 then S else A).coeff (slotEquiv v).2 := by
    change slotPoint φ A S (rename slotEquiv (X v)) = _
    rw [rename_X,slotPoint,eval₂Hom_X']
  have hv (l : Fin 2) : truncate 22 (WittVector.map ψ (planeWitt k p l)) =
      ![G,S] l := by
    apply TruncatedWittVector.ext
    intro j
    rw [coeff_truncate,WittVector.map_coeff,planeWitt,
      aevalIdentityIdentity (dep := depInProof 2 22) (l := l) j.isLt]
    rw [show ψ = _ from rfl,hx]
    fin_cases l <;> rfl
  let a : WittVector p (MvPolynomial XY k) := i.val
  let U := planeWitt k p 0
  let V := planeWitt k p 1
  let Z : Fin 2 → WittVector p (MvPolynomial XY k) := ![U^2 - a*V - a^2,V]
  let T := G^2 - i.val*S - (i.val : TruncatedWittVector p 22 R)^2
  have hw (l : Fin 2) : truncate 22 (WittVector.map ψ (Z l)) = ![T,S] l := by
    fin_cases l
    · change truncate 22 (WittVector.map ψ (U^2 - a*V - a^2)) = T
      simp only [U,V,a,map_sub,map_mul,map_pow,map_natCast,hv]
      rfl
    · exact hv 1
  have he : ψ.comp (squareChange k p i).toRingHom =
      (slotPoint φ T S).comp (rename slotEquiv).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp [ψ,squareChange,markSubst,ev,slotPoint]
    · rintro ⟨⟨l,j⟩,hj⟩
      change ψ (ev k (depInProof 2 22) Z (X ⟨(l,j),hj⟩)) = _
      erw [ev,aeval_X]
      change ψ ((Z l).coeff j) = _
      erw [← WittVector.map_coeff,← coeff_truncate (n := 22) _ (⟨j,hj⟩ : Fin 22),hw,hx]
      fin_cases l <;> rfl
  have hg : ψ (X baseG) = G.coeff 0 := hx G baseG
  have hd := map_dvd ψ h
  rw [map_pow,hg] at hd
  change G.coeff 0 ^ c ∣ (ψ.comp (squareChange k p i).toRingHom) f at hd
  rw [he] at hd
  exact hd

theorem freeSquare_of_squareChange [CharP k p] (hp : 21 < p)
    {c : ℕ} {i : Fin 5} {f : MvPolynomial XY k}
    (h : X baseG ^ c ∣ squareChange k p i f) :
    FreeSquare p c i (rename slotEquiv f) := by
  unfold FreeSquare
  dsimp only
  apply squareCofactor_descend hp
  have hc : (squareCofactor p k).comp C = C := by
    ext b
    simp [squareCofactor]
  rw [map_slotPoint,hc,map_sub,map_sub,map_mul,map_pow,map_mul,map_natCast,
    map_pow,map_natCast,squareCofactor_slot,squareCofactor_slot,squareCofactor_slot]
  simp only [show (0 : Fin 3) ≠ 1 by decide,show (2 : Fin 3) ≠ 1 by decide,
    ite_false,ite_true,← mul_pow]
  have hd := squareChange_specialize h C (squareVar p k 0 * squareVar p k 1) (squareVar p k 2)
  have hg : (squareVar p k 0 * squareVar p k 1).coeff 0 =
      X ((0,0) : SquareSlots) * X (1,0) := by
    exact map_mul (base22 p (MvPolynomial SquareSlots k)) _ _
  rw [hg,mul_pow] at hd
  exact (dvd_mul_right _ _).trans hd

#print axioms squareChange_specialize
#print axioms freeSquare_of_squareChange
end
end Buchi.S7
