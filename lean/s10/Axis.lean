import Homogenize06

open BuchiS8 MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing Arithmetic.WittCoordinateVanishing.Buchi06

namespace Buchi.S10

/-- The entire first axis survives. Only positive coordinates of the
    second axis are removed, in descending order. -/
private def axisSet (t : ℕ) : Set XY := {v | v.1.1 = 0 ∨ v.1.2 + t ≤ 21}

private def axisTop (t : ℕ) : XY := ⟨(1,21-t),by change 21-t < 22; omega⟩

private theorem axis_closed (t : ℕ) : ElimInrCondition (axisSet t) := by
  intro v hv u h₁ h₂
  rcases hv with h | h
  · exact Or.inl (h₁.trans h)
  · exact Or.inr ((Nat.add_le_add_right h₂ _).trans h)

private theorem axis_zero : axisSet 0 = Set.univ :=
  Set.eq_univ_of_forall fun v => Or.inr (Nat.le_of_lt_succ (show v.1.2 < 22 from v.2))

private theorem axis_next (t : ℕ) (ht : t < 21) :
    axisSet (t+1) = axisSet t \ {axisTop t} := by
  ext v
  have he : v = axisTop t ↔ v.1.1 = 1 ∧ v.1.2 = 21-t := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl⟩
    · exact fun h => Subtype.ext (Prod.ext h.1 h.2)
  simp only [Set.mem_sdiff,axisSet,Set.mem_ofPred_eq,Set.mem_singleton_iff,he]
  omega

private theorem axis_count (t : ℕ) (ht : t ≤ 21) : (axisSet t)ᶜ.ncard = t := by
  induction t with
  | zero => simp [axis_zero]
  | succ t ih =>
    have he : (axisSet (t+1))ᶜ = insert (axisTop t) (axisSet t)ᶜ := by
      rw [axis_next t (by omega)]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      tauto
    have h : axisTop t ∈ axisSet t := Or.inr (show 21-t+t ≤ 21 by omega)
    rw [he,Set.ncard_insert_of_notMem (by simpa using h) (Set.toFinite _),ih (by omega)]

theorem axis_remove (p : ℕ) [Fact p.Prime] (hp : BuchiS8.R < p)
    {k : Type} [Field k] [IsAlgClosed k] [CharP k p] (f : MvPolynomial XY k) (hf : f ≠ 0)
    (hd : ExpCardCondition (baseWeight p) f (BuchiS8.gamma * p^21)) :
    ∃ H : MvPolynomial XY k, H ≠ 0 ∧ H ∈ supported k {v : XY | v.1.1 = 0 ∨ v.1.2 = 0} ∧
      H ∈ idealDep p ((42 * delta₀ : ℕ):ℝ) f := by
  have hq : f ∈ submoduleDep p (depInProof 2 22) k 1 (BuchiS8.gamma:ℝ) := by
    intro a ha
    exact (Buchi.S8.weightBound (fun i : XY => i.1.2) p (Fact.out : p.Prime).pos
      a BuchiS8.gamma).mpr (hd a ha)
  have steps (t : ℕ) (ht : t ≤ 21) :
      SupportedCondition (idealDep p ((t * 2 * delta₀ : ℕ):ℝ) f) (axisSet t) := by
    induction t with
    | zero =>
      rw [axis_zero,zero_mul,zero_mul,Nat.cast_zero]
      exact initial f hf
    | succ t ih =>
      have hpos : (axisTop t).1.2 ≠ 0 := by change 21-t ≠ 0; omega
      obtain ⟨h₁,h₂,h₃⟩ := twoRegimes.1
      have hc : ((t.succ * 2 * delta₀ : ℕ):ℝ) = ((t * 2 * delta₀ : ℕ):ℝ) + 2 * delta₀ := by
        rw [Nat.succ_mul,Nat.add_mul,Nat.cast_add]
        simp
      rw [axis_next t (by omega),hc]
      refine removeSlot p k 2 21 (axisSet t) (axisTop t) f _ BuchiS8.gamma delta₀ e₀
        (axis_closed t) hpos hq h₁ h₂ h₃ ?_ (ih (by omega))
      rw [axis_count _ (by omega),factEq]
      exact removalCost t p (by omega) hp
  have he : axisSet 21 = {v : XY | v.1.1 = 0 ∨ v.1.2 = 0} := by
    ext v
    simp [axisSet]
  obtain ⟨H,hJ,hn,hS⟩ := steps 21 le_rfl
  rw [he] at hS
  exact ⟨H,hn,hS,hJ⟩

#print axioms axis_remove
end Buchi.S10
