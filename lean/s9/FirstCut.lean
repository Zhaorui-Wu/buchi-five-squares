import PairTwice
import BoxToJets
namespace Buchi.S9.Iterated
noncomputable section
variable {m : ℕ}

def jointIndex (a : Increments m →₀ ℕ) (b : Fin m →₀ ℕ) : Both m →₀ ℕ :=
  a.mapDomain (fun i => (false,i)) +
  b.mapDomain (fun i => (true,true,i.succ))

private theorem push_weight {ι σ : Type} (w : σ → ℕ) (f : ι → σ) (b : ι →₀ ℕ) :
    Finsupp.weight w (b.mapDomain f) = Finsupp.weight (w ∘ f) b := by
  rw [Finsupp.weight_apply,Finsupp.weight_apply,Finsupp.sum_mapDomain_index]
  · rfl
  · simp
  · simp [add_mul]

theorem joint_weight (p : ℕ) (a : Increments m →₀ ℕ) (b : Fin m →₀ ℕ) :
    Finsupp.weight (bothCost p) (jointIndex a b) =
      wt p a + Finsupp.weight (fun j => p^(j.val+1)) b := by
  rw [jointIndex, map_add, push_weight, push_weight]
  congr 1
  · simp [Finsupp.weight_eq_sum,wt,bothCost,mul_comm]


/-- Low rows of the first determinant, in the original affine ring.
    Positive second-vector increments charge exactly their raw weight. -/
theorem first_cut {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime]
    (f : MvPolynomial (Increments 21) k)
    {a : Increments 21 →₀ ℕ} {b : Fin 21 →₀ ℕ} {z : ℕ}
    (ha : wt p a ≤ z * p^21)
    (hb : Finsupp.weight (rawSide p) b ≤ reserve9 * p^21) :
    (twice k 21 p f).coeff (jointIndex a b) ∈
      Ideal.span (charged p f ((z + reserve9) * p^21)) := by
  apply twice_charged
  rw [joint_weight,add_mul]
  exact Nat.add_le_add ha hb

#print axioms first_cut
end
end Buchi.S9.Iterated
