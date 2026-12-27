import Mathlib
import BranchRRLine
import BranchRRColumn
import BranchJetDet

/-! The local contact bound for the determinantal plane equation.
All branches above one target point enter the same cokernel estimate. -/
open AlgebraicFunctionFields.V Module PowerSeries
namespace Buchi.S2
noncomputable section
variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]
    [IsAlgClosed k] [submoduleInProof_4 k F]
    {S U : Dv k F} {d : ℕ} {f g h : F}

theorem rr_local (hf : f ≠ 0) (hg : g ≠ 0)
    (hs : S = -(natDegreeBound k f ⊓ natDegreeBound k g)) (hS : 0 < S.degree)
    (hd : U.degree = (genusImpl k F : ℤ) - 1) (hu : pImpl U = ⊥)
    (w : Basis (Fin d) k (pImpl (S+U))) (A B : Matrix (Fin d) (Fin d) k)
    (he : ∀ j, h * (w j).val = f * (∑ i, algebraMap k F (A i j) * (w i).val) +
      g * (∑ i, algebraMap k F (B i j) * (w i).val)) :
    RRLocal S f g h (rrMatrix A B).det := by
  intro hm hn hh I _ p hp ι ho x y z τ e ht
  let n (i : I) := (min (e i : ℕ∞) (τ i).order).toNat
  have hv (i : I) : (n i : ℕ∞) = min (e i : ℕ∞) (τ i).order :=
    ENat.natCast_toNat (ne_of_lt ((min_le_left _ _).trans_lt
      (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top _))))
  obtain ⟨l,hl,hord⟩ := rr_line (f:=⟨f,hm⟩) (g:=⟨g,hn⟩) (h:=⟨h,hh⟩) (S:=S)
    hf hg hs hS p ι ho x y z τ e n ht hv
  have hj := rrJet_basis p n ι ho hp hl l.property hord hd hu w
  rw [AlgHom.map_det]
  exact jet_det ((rrMatrix A B).map (MvPolynomial.aeval ![x,y,z])) e n τ
    (fun i j => rrGerm (S+U) (p i) (ι i) (ho i) (w j)) (fun i => (ht i).1) hv hj
    (fun i j => rrMatched_col (ht i) w A B j (he j))

#print axioms rr_local
end
end Buchi.S2
