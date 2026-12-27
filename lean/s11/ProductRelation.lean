import WitnessFamily

open Polynomial Buchi.S9
namespace Buchi.S11
variable {k S L : Type} [Field k] [CommRing S] [Field L]

theorem deg_mul {σ : S →+* S[X]} {a b : S} {d e P : ℕ}
    (ha : (σ a).natDegree ≤ d*P) (hb : (σ b).natDegree ≤ e*P) :
    (σ (a*b)).natDegree ≤ (d+e)*P := by
  rw [map_mul, Nat.add_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add ha hb)

theorem product_relation (ι : k[X][X] →+* S) (σ : S →+* S[X]) (b : S →+* L)
    (s : Set S) (N d R K P : ℕ) (l : List k[X][X])
    (row : ∀ F ∈ l, ∃ (A : k[X]) (z u : S), A ≠ 0 ∧ A.natDegree ≤ d ∧
        b z ≠ 0 ∧ (σ z).natDegree ≤ N*P ∧ (σ u).natDegree ≤ (N+d+R)*P ∧
        (σ (u*ι F)).natDegree ≤ (N+d+R)*P ∧
        (σ (z*ι (C A))).natDegree ≤ (N+d+R)*P ∧
        z*ι (C A) - u*ι F ∈ scaledSpan σ s ((K+(N+d+R))*P)) :
    ∃ (A : k[X]) (z u : S), A ≠ 0 ∧ A.natDegree ≤ l.length*d ∧
      b z ≠ 0 ∧ (σ z).natDegree ≤ l.length*N*P ∧
      (σ u).natDegree ≤ l.length*(N+d+R)*P ∧
      (σ (z*ι (C A))).natDegree ≤ l.length*(N+d+R)*P ∧
      z*ι (C A) - u*ι l.prod ∈ scaledSpan σ s ((K+l.length*(N+d+R))*P) := by
  induction l with
  | nil => exact ⟨1,1,1,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩
  | cons F l ih =>
    obtain ⟨A,z,u,ha,da,hz,dz,du,df,dh,eq⟩ := row F (by simp)
    obtain ⟨B,y,v,hb,db,hy,dy,dv,dg,eq'⟩ := ih (fun G h => row G (List.mem_cons_of_mem _ h))
    rw [List.length_cons, List.prod_cons, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
    refine ⟨B*A,y*z,v*u,mul_ne_zero hb ha,natDegree_mul_le.trans (Nat.add_le_add db da),
      by rw [map_mul]; exact mul_ne_zero hy hz,deg_mul dy dz,deg_mul dv du,?_,?_⟩
    · rw [map_mul C B A, map_mul ι, mul_mul_mul_comm y z]
      exact deg_mul dg dh
    · rw [map_mul, map_mul ι, map_mul ι, show
        y*z*(ι (C B)*ι (C A)) - v*u*(ι F*ι l.prod) =
        (y*ι (C B)) * (z*ι (C A) - u*ι F) +
        (u*ι F) * (y*ι (C B) - v*ι l.prod) by ring]
      apply add_mem
      · exact scaled_mono (by simp only [Nat.add_mul]; omega) (scaled_mul dg eq)
      · exact scaled_mono (by simp only [Nat.add_mul]; omega) (scaled_mul df eq')

#print axioms product_relation
end Buchi.S11
