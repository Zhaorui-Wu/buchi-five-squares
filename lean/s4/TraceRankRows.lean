import TraceRankImage

open PowerSeries (coeff)
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K k I : Type} [Field K] [Field k] {m n : ℕ}

def Row.extend (b : Row K) (φ : K →+* k) : Row k :=
  ⟨b.origin.map φ,b.e,b.order,PowerSeries.map φ b.ordinate⟩

theorem Row.extend_coeff (b : Row K) (φ : K →+* k) (c : Fin n × Fin (m+1)) :
    coeff (b.extend φ).order ((b.extend φ).term c) = φ (coeff b.order (b.term c)) := by
  rw [← PowerSeries.coeff_map]
  unfold Row.term Row.abscissa Row.shift Row.extend
  cases b.origin <;> simp

def Row.jetEval (b : Row k) (m : ℕ) (N : Fin n → Polynomial k) : PowerSeries k :=
  ∑ c, PowerSeries.C (vectorOf m N c) * b.term c

theorem below_extend_ker (b : I → Row K) (φ : K →+* k) (N : Fin n → Polynomial k) :
    ((system n m (below b)).map φ).mulVec (vectorOf m N) = 0 ↔
      ∀ i, PowerSeries.X ^ (b i).order ∣ ((b i).extend φ).jetEval m N := by
  have he : (system n m (below b)).map φ = system n m (fun i => (below b i).extend φ) := by
    ext i c
    exact ((below b i).extend_coeff φ c).symm
  rw [he,system_ker]
  simp only [PowerSeries.X_pow_dvd_iff]
  exact ⟨fun h i t ht => h ⟨i,⟨t,ht⟩⟩,fun h a => h a.1 a.2.val a.2.isLt⟩

theorem Row.jetEval_apply (b : Row k) (N : Fin n → Polynomial k)
    (hN : ∀ j, (N j).natDegree ≤ m)
    {R : Type} [CommRing R] (φ : PowerSeries k →+* R) (ξ y : R)
    (hx : φ b.abscissa = φ b.scale * ξ)
    (hy : φ b.ordinate = φ b.scale * y) :
    φ (b.jetEval m N) = φ b.scale ^ (m+n) *
      ∑ j : Fin n, Polynomial.eval₂ (φ.comp PowerSeries.C) ξ (N j) * y^j.val := by
  rw [Row.jetEval,map_sum,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hN j)),
    ← Fin.sum_univ_eq_sum_range,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Row.term_eq]
  simp only [vectorOf,map_mul,map_pow,hx,hy,mul_pow,RingHom.comp_apply]
  have h : φ b.scale ^ (m+n-i.val-j.val) * φ b.scale ^ i.val * φ b.scale ^ j.val =
      φ b.scale ^ (m+n) := by
    rw [← pow_add,← pow_add,show m+n-i.val-j.val+i.val+j.val = m+n by omega]
  rw [← h]
  ring

#print axioms below_extend_ker
#print axioms Row.jetEval_apply
end Buchi.S4.Window.NF.RR
