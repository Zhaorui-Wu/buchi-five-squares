import TraceFromRRRows
import TraceFromRRSelect

open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} {K : Type} [Field K] [Algebra E K] {m n : ℕ}

def Row.scale (r : Row K) : PowerSeries K :=
  r.origin.elim (PowerSeries.X^r.e) (fun _ => 1)

theorem Row.term_eq (r : Row K) (c : Fin n × Fin (m+1)) :
    r.term c = r.scale ^ (m+n-c.2.val-c.1.val) *
      (r.abscissa ^ c.2.val * r.ordinate ^ c.1.val) := by
  unfold Row.term Row.shift Row.scale
  cases r.origin <;> simp [pow_mul]

def Row.expand (r : Row K) (m : ℕ) (N : Fin n → Polynomial E) : PowerSeries K :=
  ∑ c, PowerSeries.C (coeffVector K m N c) * r.term c

theorem Row.kernel_iff {I : Type} (r : I → Row K) (N : Fin n → Polynomial E) :
    (system n m r).mulVec (coeffVector K m N) = 0 ↔ ∀ i,
      PowerSeries.coeff (r i).order ((r i).expand m N) = 0 :=
  system_ker _ _

/-- The matrix really expands N(ξ,y), or λ^(m+n)N(ξ,y) at infinity,
where λ=τ^e. Taking R to be the Laurent series field permits poles of ξ,y. -/
theorem Row.expand_eval (r : Row K) (N : Fin n → Polynomial E)
    (hN : ∀ j, (N j).natDegree ≤ m)
    {R : Type} [CommRing R] (φ : PowerSeries K →+* R) (ξ y : R)
    (hx : φ r.abscissa = φ r.scale * ξ)
    (hy : φ r.ordinate = φ r.scale * y) :
    φ (r.expand m N) = φ r.scale ^ (m+n) *
      ∑ j : Fin n, Polynomial.eval₂ (φ.comp (PowerSeries.C.comp (algebraMap E K))) ξ
        (N j) * y^j.val := by
  rw [Row.expand,map_sum,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hN j)),
    ← Fin.sum_univ_eq_sum_range,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Row.term_eq]
  simp only [coeffVector,map_mul,map_pow,hx,hy,mul_pow,RingHom.comp_apply]
  have h : φ r.scale ^ (m+n-i.val-j.val) * φ r.scale ^ i.val * φ r.scale ^ j.val =
      φ r.scale ^ (m+n) := by
    rw [← pow_add,← pow_add,show m+n-i.val-j.val+i.val+j.val = m+n by omega]
  rw [← h]
  ring

#print axioms Row.expand_eval
end Buchi.S4.Window.NF.RR
