import FirstNullSolve

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial WittVector Buchi.S11
namespace Buchi.S7
noncomputable section

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type}
local notation "A" => idealMvPowerSeries K (fun _ : ι => 22)
local notation "E" => elimInr (fun _ : κ => 22)
local notation "B" => MvPolynomial E A
local notation "W" => TruncatedWittVector p 22 B
local notation "liftW" => flowMap p (R := B) (L := MvPolynomial Slot B) C

theorem label_base (κ : Type) (g : ι) :
    (rawLabel p K κ g).coeff 0 = C (baseSlot K g) := by
  rw [rawLabel,flowMap_coeff,originalWitt,coeff_truncate]
  erw [aevalIdentity,WittVector.coeff_mk,dite_eq_left (by decide)]
  rfl

private theorem solved_lift {P Q : Type} [CommRing P] [CommRing Q] (f : P →+* Q)
    (i : Fin 5) (T S y z : P) (he : flowMark T S i = y^2 + z) :
    flowMark (f T) (f S) i - (f y)^2 = f z := by
  have hm := congrArg f he
  simp only [flowMark,map_add,map_mul,map_natCast,map_pow] at hm
  exact sub_eq_iff_eq_add'.mpr hm

private theorem one_solved (Y : Fin 5 → W) (T S : W) (m : MarkData ι κ)
    (hgh : m.g ≠ m.h) (hy : Y m.i = solvedRoot p K m)
    (he : flowMark T S m.i = Y m.i ^ 2 + rawError p K ι m.theta) :
    SolvedMark (liftW T) (liftW S) (liftW ∘ Y) m.g := by
  refine ⟨m.i,m.h,m.lam,m.theta,hgh,?_,?_⟩
  · rw [Function.comp_apply,flowMap_coeff,hy,solvedRoot]
    change C (base22 p B (_ * _ + _)) = _
    rw [map_add (base22 p B), map_mul (base22 p B), map_add, map_mul,
      liftedError, flowMap_coeff]
    change C ((rawLabel p K κ m.g).coeff 0) * C ((rawLabel p K κ m.h).coeff 0) + _ = _
    rw [label_base,label_base]
    rfl
  · exact solved_lift liftW m.i T S (Y m.i) (rawError p K ι m.theta) he

variable [CharP K p] (r : Fin 5 → ι) (d e : MarkData ι κ)
    (ρ : κ → MvPolynomial ι ℤ) (x y : ι)
local notation "ψ" => flowMap p (restoreErrors p K ρ)

theorem solved_pair (hp : 21 < p) (hij : d.i ≠ e.i)
    (hd : d.g ≠ d.h) (he : e.g ≠ e.h) :
    SolvedMark (liftW (solvedT p K r d e)) (liftW (solvedS p K r d e))
      (liftW ∘ solvedY p K r d e) d.g ∧
    SolvedMark (liftW (solvedT p K r d e)) (liftW (solvedS p K r d e))
      (liftW ∘ solvedY p K r d e) e.g := by
  obtain ⟨hl,hr⟩ := solved_values p K r d e hp hij
  exact ⟨one_solved p K _ _ _ d hd (by simp [solvedY]) hl,
    one_solved p K _ _ _ e he (by simp [solvedY,hij.symm]) hr⟩

theorem rawLabel_restore (z : ι) : ψ (rawLabel p K κ z) = originalWitt p K z := by
  apply TruncatedWittVector.ext
  intro i
  rw [flowMap_coeff,rawLabel,flowMap_coeff,restoreErrors,eval_C]

theorem rawError_restore (a : κ) :
    ψ (rawError p K ι a) = truncate 22 (labelledEquations p K ρ a) := by
  rw [rawError,flowMap,RingHom.liftOfSurjective_comp_apply]
  exact restoreErrors_witt p ρ a

theorem root_restore (hd : d.Valid ρ x y r) :
    ψ (solvedRoot p K d) = originalWitt p K (r d.i) := by
  rw [solvedRoot,map_add,map_mul,rawLabel_restore,rawLabel_restore,rawError_restore,
    labelledEquations,hd.2.1,map_sub,map_mul,aeval_X,aeval_X,aeval_X,map_sub,map_mul]
  exact add_sub_cancel _ _

theorem restore_pair (hp : 21 < p) (hij : d.i ≠ e.i)
    (hd : d.Valid ρ x y r) (he : e.Valid ρ x y r) :
    ψ (solvedT p K r d e) = originalWitt p K x ∧
    ψ (solvedS p K r d e) = originalWitt p K y ∧
    ∀ a, ψ (solvedY p K r d e a) = originalWitt p K (r a) := by
  have hy (a) : ψ (solvedY p K r d e a) = originalWitt p K (r a) := by
    unfold solvedY
    split
    · subst a
      exact root_restore p K r d ρ x y hd
    split
    · subst a
      exact root_restore p K r e ρ x y he
    · exact rawLabel_restore p K ρ _
  have hm (m : MarkData ι κ) (hv : m.Valid ρ x y r)
      (h : flowMark (solvedT p K r d e) (solvedS p K r d e) m.i = solvedValue p K r d e m) :
      flowMark (ψ (solvedT p K r d e)) (ψ (solvedS p K r d e)) m.i =
        flowMark (originalWitt p K x) (originalWitt p K y) m.i := by
    have hh := congrArg ψ h
    rw [solvedValue,map_add,map_pow,hy,rawError_restore,labelledEquations,hv.2.2] at hh
    simp only [flowMark,sqRelation,mark,originalWitt,map_sub,map_pow,map_add,map_mul,
      map_natCast,aeval_X,add_sub_cancel] at hh ⊢
    exact hh
  obtain ⟨h₁,h₂⟩ := solved_values p K r d e hp hij
  obtain ⟨ht,hs⟩ := recover_marks _ _ (mark_difference_unit p A hp d.i e.i hij)
    _ _ _ _ (hm d hd h₁) (hm e he h₂)
  exact ⟨ht,hs,hy⟩

#print axioms solved_pair
#print axioms restore_pair
end
end Buchi.S7
