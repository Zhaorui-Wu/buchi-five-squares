import AACDefinitions
import Schedule
import RawWeight
open BuchiS8 MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Arithmetic.WittCoordinateVanishing.Buchi06

abbrev Pos := elimInr (depInProof 3 22)
def bij : Pos ≃ Slot where
  toFun x := (x.1.1, ⟨x.1.2,x.2⟩)
  invFun x := ⟨(x.1,x.2.val), x.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

def liftSet (S : Support) : Set Pos := {x | S (bij x)}
theorem liftClosed (S : Support) (hs : downward S) : ElimInrCondition (liftSet S) := by
  intro x hx y hy he
  exact hs (bij x) (bij y) hx hy he

theorem liftDrop (S : Support) (y : Slot) :
    liftSet (dropOne S y) = liftSet S \ {bij.symm y} := by
  ext x
  simp [liftSet, dropOne, Equiv.eq_symm_apply]

theorem liftCount (S : Support) (d : ℕ) (hd : missing S d) :
    (liftSet S)ᶜ.ncard = d := by
  obtain ⟨f,hf,h⟩ := hd
  have hg : Function.Injective (bij.symm ∘ f) := bij.symm.injective.comp (fun _ _ => hf _ _)
  have he : (liftSet S)ᶜ = Set.range (bij.symm ∘ f) := by
    ext x
    simp only [Set.mem_compl_iff, liftSet, Set.mem_setOf_eq, h, Set.mem_range,
      Function.comp_apply, Equiv.symm_apply_eq]
  rw [he, Set.ncard_range_of_injective hg, Nat.card_fin]

theorem factEq (d : ℕ) : d.factorial = fact d := by
  induction d <;> simp_all [Nat.factorial, fact]

theorem raw {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {Q : idealMvPowerSeries K (depInProof 3 22)} {d : ℕ} (h : Q ∈ submoduleDep p _ K 1 (d:ℝ)) :
    ExpCardCondition (fun i : Pos => p ^ i.1.2) Q (d*p^21) := by
  intro a ha
  apply (Buchi.S8.weightBound (fun i : Pos => i.1.2) p (Fact.out : p.Prime).pos a d).mp
  exact h ha

#print axioms raw
end Arithmetic.WittCoordinateVanishing.Buchi06
