import JetResNonzero
import JetResSlice

/-! If V·z = U along the branch, eliminate the ordinate and extract
the first nonzero base coefficient. In particular, V may vanish at
the special fiber: no division of values at the origin is involved. -/
open Polynomial
namespace Buchi.S4.Window.NF.RR.JD
noncomputable section
variable {K : Type} [Field K] {n m : ℕ} {F U V : K[X][X]}

theorem jetRes_specialize (hf : F.Monic) (hd : F.natDegree = n) (hn : 0 < n)
    (hu : U.natDegree ≤ m) (hv : V.natDegree ≤ m)
    (hc : IsCoprime (F.map (algebraMap K[X] (FractionRing K[X])))
      (V.map (algebraMap K[X] (FractionRing K[X]))))
    (y z : PowerSeries K) (hy : F.eval₂ coeToPowerSeries.ringHom y = 0)
    (hz : V.eval₂ coeToPowerSeries.ringHom y * z = U.eval₂ coeToPowerSeries.ringHom y) :
    ∃ (j : ℕ) (q : K[X]), q ≠ 0 ∧ q.natDegree ≤ n ∧
      (∀ i, q.coeff i = ((jetRes F U V n m).coeff i).coeff j) ∧ q.eval z.constantCoeff = 0 :=
  jet_slice (jetRes_ne_zero hf hd hu hv hc) (jetRes_degree F U V n m) z
    (jetRes_eval _ y z F U V hn hd.le hu hv hy hz)

#print axioms jetRes_specialize
end
end Buchi.S4.Window.NF.RR.JD
