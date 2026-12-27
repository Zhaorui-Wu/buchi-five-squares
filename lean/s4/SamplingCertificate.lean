import SamplingMinors
import ProjectionDegree
open AlgebraicFunctionFields.V Module IntermediateField MvPolynomial
noncomputable section
namespace Buchi.S4

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F]
  [CharZero k]

/-- Sampling certificate for §4.6. From an irreducible equation for a
generating pair with the common pole budget, construct n²+1 distinct
places over 0,...,n². The actual evaluation matrix has the coefficient
line as its kernel. Normalizing at one nonzero coefficient gives all
ratios by square determinants of order at most (n+1)². -/
theorem samplingCertificate {x y : F} (hx : Transcendental k x)
    {G : MvPolynomial (Fin 2) k} (hi : Irreducible G) (hr : aeval ![x,y] G = 0)
    (hgen : k⟮x,y⟯ = ⊤) (hy : y ∈ pImpl (natDegreeBound k x)⁻) :
    let n := finrank k⟮x⟯ F
    G.totalDegree = n ∧ Fintype.card (SampleIndex n) ≤ (n+1)^2 ∧
    ∃ P : Fin (n^2+1) → valuationSubringInProof k F, Function.Injective P ∧
      (∀ i, (natDegreeBound k x)⁻ (P i) = 0 ∧ (P i).ev x = (i.val:k)) ∧
      let A := sampleMatrix (fun i => (P i).ev y)
      let g := sampleCoeffs G n
      (∀ c, A.mulVec c = 0 ↔ ∃ a : k, c = a • g) ∧
      ∃ j, g j ≠ 0 ∧ ∃ r : SampleIndex n ↪ Option (Fin (n^2+1)),
        let D := (augmented A j).submatrix r id
        D.det ≠ 0 ∧ ∀ i, g i / g j = (D.updateCol i (rhs r)).det / D.det := by
  let n := finrank k⟮x⟯ F
  have hd := planeDegreeEq hx hi hr hgen hy
  obtain ⟨P,hinj,hP⟩ := integerGrid hx (n^2+1)
  have hk := sampleMatrixLine hx hy (show finrank k⟮x⟯ F = n from rfl) hi hr hd hinj hP
  have hne : (sampleCoeffs G n) ≠ 0 := by
    intro he
    have h := sampleInvert (show G.totalDegree ≤ n from hd.le)
    rw [he] at h
    exact hi.ne_zero (by simpa [samplePolynomial] using h.symm)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  exact ⟨hd,sampleColumns n,P,hinj,hP,hk,j,hj,kernelMinors _ _ hk j hj⟩

#print axioms samplingCertificate
end Buchi.S4
