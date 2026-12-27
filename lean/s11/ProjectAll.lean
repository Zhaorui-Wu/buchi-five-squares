import FactorList
import ProjectRow
import SignCaps
open Polynomial Buchi.S9 BuchiS8
namespace Buchi.S11
variable {k S L E : Type} [Field k] [CommRing S] [Field L] [Field E]

/-- Projection with repetitions. Restore the nonvanishing cofactor at the end. -/
theorem project_all (ι : k[X][X] →+* S) (σ : S →+* S[X]) (b : S →+* L)
    (a : k[X][X] →+* E) (s : Set S) (P : ℕ)
    (hd : ∀ (F : k[X][X]) (d : ℕ), (∀ j ∈ F.support, (F.coeff j).natDegree+j ≤ d) →
      (σ (ι F)).natDegree ≤ d*P)
    (ev : ∀ G, a G ≠ 0 → b (ι G) ≠ 0)
    (B : k[X][X]) (hb : B ≠ 0) (db : ∀ j ∈ B.support, (B.coeff j).natDegree+j < R)
    (hs : ι B ∈ scaledSpan σ s (R*P))
    (loc : ∀ G, (∀ V ∈ family ι σ b s R N₀ halfK P, G ∣ V) → a G ≠ 0) :
    ∃ (A : k[X]) (U : S), A ≠ 0 ∧ A.natDegree ≤ projD ∧ b U ≠ 0 ∧
      (σ U).natDegree ≤ (R*N₀+R)*P ∧ U*ι (C A) ∈ scaledSpan σ s (d₀*P) := by
  obtain ⟨G,l,e,hG,dG,hl,hf⟩ := factor_list a B R hb db
  have dg := hd G R (fun i hi => (dG i hi).le)
  let d := 4*(R^29)^2
  have ex (F) (h : F ∈ l) : ∃ Q ∈ family ι σ b s R N₀ halfK P, ¬ F ∣ Q := by
    by_contra! hx
    exact loc F hx (hf F h).2.1
  obtain ⟨A,z,u,ha,da,hz,dz,du,_,he⟩ :=
    product_relation ι σ b s N₀ d R halfK P l (fun F h =>
      project_row ι σ b s N₀ R halfK P (by decide +kernel) hd F (hf F h).1
        (factor_degree_lt hb (hf F h).2.2 db) (ex F h))
  obtain ⟨cap,cap'⟩ := factor_caps
  refine ⟨A,z*ι G,ha,da.trans ((Nat.mul_le_mul_right d hl).trans cap),
    by rw [map_mul]; exact mul_ne_zero hz (ev G hG),?_,?_⟩
  · exact (deg_mul dz dg).trans (Nat.mul_le_mul_right P
      (Nat.add_le_add_right (Nat.mul_le_mul_right N₀ hl) R))
  have c : halfK + l.length*(N₀+d+R) + R ≤ d₀ :=
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _) _).trans cap'
  rw [show z*ι G*ι (C A) = ι G*(z*ι (C A)-u*ι l.prod)+u*ι B by rw [e,map_mul]; ring]
  refine add_mem (scaled_mono ?_ (scaled_mul dg he)) (scaled_mono ?_ (scaled_mul du hs))
  · rw [← Nat.add_mul, add_comm R]
    exact Nat.mul_le_mul_right P c
  · rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right P ((Nat.add_le_add_right (Nat.le_add_left _ _) _).trans c)

#print axioms project_all
end Buchi.S11
