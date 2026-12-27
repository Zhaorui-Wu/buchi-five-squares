import TraceRankPolynomial
import TraceRankBase

open AlgebraicFunctionFields.V IntermediateField Polynomial Module Matrix
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {R K F : Type} [CommRing R] [Field K] [Field F] [Algebra K F] {n : ℕ}

/-- Cramer's rule in the trace pairing. Entries may be computed before
passing to the function field. -/
theorem traceCramer (φ : R →+* K) (G : Matrix (Fin n) (Fin n) R)
    (b : Basis (Fin n) K F) (t : Fin n → R) (f : F)
    (hg : φ.mapMatrix G = Algebra.traceMatrix K b)
    (ht : ∀ i, φ (t i) = Algebra.trace K F (f * b i)) :
    algebraMap K F (φ G.det) * f =
      ∑ i : Fin n, algebraMap K F (φ (G.cramer t i)) * b i := by
  have ht' : φ ∘ t = (φ.mapMatrix G).mulVec (b.equivFun f) := by
    rw [hg,Algebra.traceMatrix_of_basis_mulVec]
    exact funext ht
  have he : φ ∘ (G.cramer t) = φ G.det • b.equivFun f := by
    rw [cramer_eq_adjugate_mulVec]
    have he' : φ ∘ (G.adjugate.mulVec t) = (φ.mapMatrix G.adjugate).mulVec (φ ∘ t) :=
      funext (φ.map_mulVec G.adjugate t)
    rw [he',RingHom.map_adjugate,ht',mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,
      RingHom.map_det]
  have he' (i) : φ (G.cramer t i) = φ G.det * b.repr f i := congrFun he i
  simp_rw [he',← Algebra.smul_def,mul_smul,← Finset.smul_sum,Basis.sum_repr]

theorem cramerDegree {k : Type} [Field k] {r : ℕ}
    (p t : Fin n → Polynomial k) (hp : ∀ i, (p i).natDegree ≤ n-i.val)
    (ht : ∀ i, (t i).natDegree ≤ r+i.val) (j : Fin n) :
    ((planeGram p).cramer t j).natDegree ≤ n * (2*n+r) := by
  rw [cramer_apply]
  refine (degreeDet _ (d := 2*n+r) ?_).trans (by rw [Fintype.card_fin])
  intro i l
  by_cases hj : l = j
  · subst l
    rw [updateCol_self]
    exact (ht i).trans (by omega)
  rw [updateCol_ne hj]
  simp only [planeGram,Matrix.of_apply,Matrix.trace,Matrix.diag_apply]
  apply natDegree_sum_le_of_forall_le
  intro u _
  by_cases h : ((planeCompanion p)^(i.val+l.val)) u u = 0
  · simp [h]
  exact (Nat.le_of_add_le_add_right (powerWeight p hp _ _ _ h)).trans (by omega)

#print axioms traceCramer

variable {k : Type} [Field k] [IsAlgClosed k] [Algebra k F] [submoduleInProof_4 k F]
  {a y f : F} {r : ℕ} {q : valuationSubringInProof k F}

/-- Every function in L(rq) has a bounded-degree polynomial numerator
over the *same* discriminant. No Puiseux coefficients are used here. -/
theorem boundedNumerator (p : Fin n → Polynomial k) (b : Basis (Fin n) k⟮a⟯ F)
    (hb : ∀ i, b i = y^i.val) (h : y^n + ∑ i : Fin n, aeval a (p i) * y^i.val = 0)
    (hp : ∀ i, (p i).natDegree ≤ n-i.val)
    (ht : Transcendental k a) (hq : q.valuationIdentity a < 0)
    (hf : f ∈ pImpl (Finsupp.single q (r:ℤ))) :
    ∃ N : Fin n → Polynomial k, (∀ i, (N i).natDegree ≤ n*(2*n+r)) ∧
      aeval a (planeGram p).det * f = ∑ i, aeval a (N i) * y^i.val := by
  have : FiniteDimensional k⟮a⟯ F := Module.Finite.of_basis b
  have hf₁ : IntegralAt k a f := fun _ he => integral_of_rr he hq hf
  have hf₂ := integralAt_rr_inv ht hq hf
  have hy := integralAt_plane p h
  have hy₂ := integralAt_reverse p ht.ne_zero hp h
  have htr (i : Fin n) : ∃ t : Polynomial k, t.natDegree ≤ r+i.val ∧
      aeval a t = traceValue k⟮a⟯ (f * b i) := by
    rw [hb]
    apply traceBound ht (hf₁.mul (hy.pow i.val))
    rw [pow_add,mul_mul_mul_comm,← mul_pow]
    exact hf₂.mul (hy₂.pow _)
  choose t hdeg he using htr
  obtain ⟨_,_,_,_,hev⟩ := algebraMapEqAeval_3 ht
  let φ := algebraMap (Polynomial k) k⟮a⟯
  have hφ (z : Polynomial k) : algebraMap k⟮a⟯ F (φ z) = aeval a z :=
    (IsScalarTower.algebraMap_apply (Polynomial k) k⟮a⟯ F z).symm.trans (hev z)
  have ha := planeAction p φ y b hb (by simp_rw [hφ]; exact h)
  have hg := gramAction p φ y b hb ha
  refine ⟨_,cramerDegree p t hp hdeg,?_⟩
  have hc := traceCramer φ (planeGram p) b t f hg
    (fun i => (algebraMap k⟮a⟯ F).injective ((hφ (t i)).trans (he i)))
  simpa only [hφ,hb] using hc

#print axioms boundedNumerator
end Buchi.S4.Window.NF.RR
