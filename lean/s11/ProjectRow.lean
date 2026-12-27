import ProjectOne
import ProductRelation

open Polynomial Buchi.S9
namespace Buchi.S11
variable {k S L : Type} [Field k] [CommRing S] [Field L]

/-- Clear one projected identity by the witness for Q. The multiplier
    of the F term includes the witness; the discrepancy uses it only once. -/
theorem project_row (ι : k[X][X] →+* S) (σ : S →+* S[X]) (b : S →+* L)
    (s : Set S) (N R K P : ℕ) (hR : 2 ≤ R)
    (hd : ∀ (G : k[X][X]) (d : ℕ), (∀ j ∈ G.support, (G.coeff j).natDegree + j ≤ d) →
      (σ (ι G)).natDegree ≤ d*P)
    (F : k[X][X]) (hf : Prime F)
    (df : ∀ j ∈ F.support, (F.coeff j).natDegree + j < R)
    (ex : ∃ Q ∈ family ι σ b s R N K P, ¬ F ∣ Q) :
    ∃ (A : k[X]) (z u : S), A ≠ 0 ∧ A.natDegree ≤ 4*(R^29)^2 ∧
      b z ≠ 0 ∧ (σ z).natDegree ≤ N*P ∧ (σ u).natDegree ≤ (N+4*(R^29)^2+R)*P ∧
      (σ (u*ι F)).natDegree ≤ (N+4*(R^29)^2+R)*P ∧
      (σ (z*ι (C A))).natDegree ≤ (N+4*(R^29)^2+R)*P ∧
      z*ι (C A) - u*ι F ∈ scaledSpan σ s ((K+(N+4*(R^29)^2+R))*P) := by
  obtain ⟨Q,⟨_,dq,z,hz,dz,hq⟩,hn⟩ := ex
  have hr : R ≤ R^29 := Nat.le_self_pow (by decide) R
  have he : R^28 ≤ R^29 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨A,u,v,ha,da,du,dv,hA⟩ := project_one_le F Q hf hn (R^29) (hR.trans hr)
    (fun j hj => (df j hj).le.trans hr) (fun j hj => (dq j hj).trans he)
  have dA : (σ (ι (C A))).natDegree ≤ 4*(R^29)^2*P := by
    apply hd
    intro j hj
    have hj' := le_natDegree_of_ne_zero (mem_support_iff.mp hj)
    rw [natDegree_C] at hj'
    simpa [Nat.eq_zero_of_le_zero hj'] using da
  have dF := hd F R fun j hj => (df j hj).le
  have dzu := deg_mul dz (hd u _ du)
  have hslack : (N+4*(R^29)^2)*P ≤ (N+4*(R^29)^2+R)*P :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  refine ⟨A,z,z*ι u,ha,da,hz,dz,dzu.trans hslack,deg_mul dzu dF,
    (deg_mul dz dA).trans hslack,?_⟩
  rw [hA,map_add,map_mul,map_mul,mul_add,← mul_assoc z (ι u),
    add_sub_cancel_left,mul_left_comm]
  exact scaled_mono (by simp only [Nat.add_mul]; omega) (scaled_mul (hd v _ dv) hq)

#print axioms project_row
end Buchi.S11
