import FourDeckCut
import FourNonboundary
import FourBoundaryCover
import FourPencilJet
import FourPencilVan
import FourProjectJet

/-! The chartwise intersection test with no free directions or multiplicity
choices: every component meeting the cubic is accounted for by its
actual local arc, including tangent branches through the center. -/
open PowerSeries
namespace Buchi.S2.FourBranch
open FourKind
open scoped Classical
noncomputable section
variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K] [Fintype ι]

theorem pencil_cut (P : ι → FourBranch K)
    (hm : Degree P (degree P)) (hq : MinorBound P) (h0 : ∀ i, (P i).w ≠ 0)
    (r : FourKind) (a b c d : Mark) (hw : FourWindow r a.1 b.1 c.1 d.1)
    (hnz : ∀ i, mult P i ≠ 0 → residue P i d.1 ≠ 0)
    (t : K) (F : Ternary K)
    (hf : F.IsHomogeneous (degree P - ∑ i, contact P a b c d i).toNat)
    (ha : Away r (onRoots t a.2 b.2 c.2 d.2 F))
    (hv : ∀ (x y z : K⟦X⟧) (I : ι → Prop) [DecidablePred I],
      (∀ i, I i → ∃ τ θ : K⟦X⟧, τ.constantCoeff = 0 ∧ θ.constantCoeff ≠ 0 ∧
        Van (trim ((P i).delta a b) ((P i).quad a b c d) - θ*x.subst τ)
          ((P i).cubic a b c d).order.toNat ∧
        Van (trim ((P i).delta a c) ((P i).quad a b c d) - θ*y.subst τ)
          ((P i).cubic a b c d).order.toNat ∧
        Van (trim ((P i).delta a d) ((P i).quad a b c d) - θ*z.subst τ)
          ((P i).cubic a b c d).order.toNat) →
      Van (MvPolynomial.aeval ![x,y+C t*z,z] F)
        (∑ i with I i, (intersection P a b c d i).toNat)) :
    PlaneCut P a b c d (planePoint P r a b c d) (fourExtend K r r.signPoint) := by
  refine planeCut_of_lifts P r a b c d hw hnz t F hf.totalDegree_le ha
    (fun i => Covers (P i) a b c d) ?_ ?_
  · intro i hi
    by_cases hz : mult P i = 0
    · exact covers_nonboundary P hm hq h0 r a b c d hw i hz hi
    · exact covers_boundary P r a b c d hw i hz (hnz i hz)
  intro u v w x y hl ht
  obtain ⟨A,B,D,he,hr,hc,hd⟩ := hl.pencilJet ht a b c d hw
  have hj : 1 < r.j := by cases r <;> decide
  have hk : r.j < r.last := by cases r <;> decide
  have hm' := hv A B D (fun i => Covers (P i) a b c d u.constantCoeff v.constantCoeff
    w.constantCoeff) (by
    intro i hi
    obtain ⟨s,hs,hx,hy,hz⟩ := hd (P i) hi
    obtain ⟨τ,θ,hτ,hθ,hδ⟩ := (P i).project_jet a b c d
      (by rcases hw with h|h <;> omega) (by rcases hw with h|h <;> omega)
      (by rcases hw with h|h <;> omega) (by rcases hw with h|h <;> omega)
      (by rcases hw with h|h <;> omega) (by rcases hw with h|h <;> omega)
      hc hr s hs hx hy hz
    exact ⟨τ,θ,hτ,hθ ▸ hs,hδ⟩)
  simpa only [ite_mul, one_mul, zero_mul] using pencil_van he hf hm'

#print axioms pencil_cut
end
end Buchi.S2.FourBranch
