import SecondJetShift

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing Arithmetic.WittCoordinateVanishing.Buchi06

namespace Buchi.S9
noncomputable section

section
open MvPolynomial
/- The base change argument of BaseChange06 also works over k[x,v],
   where the field version of D_map does not apply. -/
variable {ι : Type} (p : ℕ) [Fact p.Prime] (dep : ι → ℕ)
    {K E : Type} [CommRing K] [CommRing E] (f : K →+* E)

theorem vertical_D_map (I : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) :
    D p E I (map f Q) = map f (D p K I Q) := by
  let φ : idealMvPowerSeries (idealMvPowerSeries K dep) dep →+*
      idealMvPowerSeries (idealMvPowerSeries E dep) dep := map (map f)
  have hv (l : ι) : WittVector.map φ (aevalIdentity p dep (idealMvPowerSeries K dep) l) =
      aevalIdentity p dep (idealMvPowerSeries E dep) l := by
    apply WittVector.ext
    intro j
    by_cases h : j < dep l <;> simp [WittVector.map_coeff, φ, aevalIdentity, h]
    exact MvPolynomial.map_X _ _
  have hc (l : ι) : WittVector.map φ (WittVector.map C (aevalIdentity p dep K l)) =
      WittVector.map C (aevalIdentity p dep E l) := by
    apply WittVector.ext
    intro j
    by_cases h : j < dep l <;> simp [WittVector.map_coeff, φ, aevalIdentity, h]
    exact MvPolynomial.map_X _ _
  have he : φ.comp (isRelPrimeBind p dep K).toRingHom =
      (isRelPrimeBind p dep E).toRingHom.comp (map f) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [isRelPrimeBind, ev, φ, MvPolynomial.algebraMap_eq]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        isRelPrimeBind, ev, aeval_X, Pi.add_apply, Pt.map, map_X]
      rw [← WittVector.map_coeff, map_add, hv, hc]
  change (isRelPrimeBind p dep E (map f Q)).coeff I =
    map f ((isRelPrimeBind p dep K Q).coeff I)
  rw [← MvPolynomial.coeff_map]
  exact congrArg (fun x : idealMvPowerSeries (idealMvPowerSeries E dep) dep => x.coeff I) (DFunLike.congr_fun he Q).symm

end

open Polynomial
variable {k E J : Type} [Field k] [Field E] [Algebra k E]
    (p : ℕ) [Fact p.Prime]

theorem slotsOut_in {σ A : Type} [CommRing A] (f : MvPolynomial σ A[X]) :
    slotsOut (slotsIn f) = f := by
  suffices slotsOut.comp (slotsIn (σ := σ) (A := A)) = RingHom.id _
      from DFunLike.congr_fun this f
  apply MvPolynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro a
      simp [slotsIn,slotsOut]
    · simp [slotsIn,slotsOut]
  · intro i
    simp [slotsIn,slotsOut]

/-- The original vertical derivative in k[x,v,Z], before quotienting by C*. -/
def secondVertical (I : Vert →₀ ℕ) (f : (Slots k 21)[X]) : (Slots k 21)[X] :=
  (slotsIn (D p k[X][X] I (slotsOut (f.map (toVert k))))).map
    (MvPolynomial.rename vertIndex.symm).toRingHom

theorem secondVertical_point (x v : E) (I : Vert →₀ ℕ) (f : (Slots k 21)[X]) :
    secondPoint k x v (secondVertical p I f) = D p E I (secondPoint k x v f) := by
  have he : (toVert k).comp (MvPolynomial.rename vertIndex.symm).toRingHom =
      RingHom.id _ := RingHom.ext (MvPolynomial.rename_leftInverse vertIndex.symm.left_inv)
  simp only [secondVertical,secondPoint,RingHom.comp_apply,coe_mapRingHom,
    Polynomial.map_map,he,Polynomial.map_id,curveValue_eq,slotsOut_in,vertical_D_map]

theorem secondPoint_rename (x v : E) (f : (Slots k 21)[X]) :
    MvPolynomial.rename vertIndex.symm (secondPoint k x v f) =
      curveValue (aeval (R := k) x).toRingHom v f := by
  let φ := (MvPolynomial.rename (R := E) vertIndex.symm).toRingHom
  suffices φ.comp (secondPoint k x v) = curveValue (aeval (R := k) x).toRingHom v
      from DFunLike.congr_fun this f
  apply Polynomial.ringHom_ext
  · intro z
    suffices (φ.comp (secondPoint k x v)).comp C =
        (curveValue (aeval (R := k) x).toRingHom v).comp C
        from DFunLike.congr_fun this z
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ,secondPoint,curveValue,toVert]
    · intro i
      simp [φ,secondPoint,curveValue,toVert]
  · simp [φ,secondPoint,curveValue,toVert]

namespace SecondJetInput
variable {p} {x v : E} {G : (Slots k 21)[X]} (s : SecondJetInput p x v G J)

def lift (i : J) : (Slots k 21)[X] :=
  (secondBaseShift p k (secondVertical p (s.I i) G)).coeff (s.j i)

/-- The finite list is obtained by specializing genuine polynomial
    representatives, with neither localization nor extra denominators. -/
theorem specialize [CharP k p] [PerfectRing k p] [CharP E p] (i : J) :
    s.T i = curveValue (aeval (R := k) x).toRingHom v (s.lift i) := by
  rw [s.jet, ← secondPoint_rename, lift, ← s.shift_coeff _ _ (s.hj i), secondVertical_point]
  rfl

#print axioms specialize
end SecondJetInput
end
end Buchi.S9
