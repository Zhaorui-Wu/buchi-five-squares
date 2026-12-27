import ApplySeven
import MomentWitness

open Polynomial Buchi.S9
namespace Buchi.S11
variable {S : Type} [CommRing S]

theorem scaled_mono {σ : S →+* S[X]} {s : Set S} {d e : ℕ} (h : d ≤ e) :
    scaledSpan σ s d ≤ scaledSpan σ s e :=
  AddSubmonoid.closure_mono (by
    rintro _ ⟨g,hg,u,rfl,hu⟩
    exact ⟨g,hg,u,rfl,hu.trans h⟩)

theorem scaled_gen {σ : S →+* S[X]} {s : Set S} {x : S} (h : x ∈ s) :
    x ∈ scaledSpan σ s 0 :=
  AddSubmonoid.subset_closure ⟨x,h,1,(one_mul _).symm,by simp⟩

variable (σ : S →+* S[X]) (s : Set S)

/-- Charge multipliers of the old equation, the divisor, and the discrepancy. -/
theorem restore_moment (L B C T A Q : S) (R P N m g : ℕ)
    (hR : 2 ≤ R) (hm : m ≤ N) (hg : g ≤ N-m+1)
    (hb : C^m * Q ∈ scaledSpan σ s (4*R^2*P)) (ht : T^g ∈ s)
    (hD : L - (B*C + T*A) ∈ scaledSpan σ s (2*R*P))
    (dL : (σ L).natDegree ≤ P) (dB : (σ B).natDegree ≤ R*P)
    (dC : (σ C).natDegree ≤ R*P) (dT : (σ T).natDegree ≤ P)
    (dA : (σ A).natDegree ≤ 2*R*P) (dQ : (σ Q).natDegree ≤ R*P) :
    L^N * Q ∈ scaledSpan σ s ((5*R^2 + (2*R+1)*N)*P) := by
  let e := (2*R+1)*P
  have ep : e = 2*(R*P) + P := by unfold e; ring
  have db : (σ (B*C)).natDegree ≤ e := by
    rw [map_mul, ep]
    exact natDegree_mul_le.trans ((Nat.add_le_add dB dC).trans (by omega))
  have da : (σ (T*A)).natDegree ≤ e := by
    rw [map_mul, ep]
    exact natDegree_mul_le.trans ((Nat.add_le_add dT dA).trans (by rw [mul_assoc]; omega))
  obtain ⟨b,c,d,h,ub,uc,ud⟩ := moment_witness σ L B C T A (L-(B*C+T*A))
    N m g e (by abel) hm hg (dL.trans (by omega)) (dB.trans (by omega)) db
    (dA.trans (by rw [mul_assoc]; omega)) da
  have budget : (5*R^2 + (2*R+1)*N)*P = 5*(R^2*P) + N*e := by unfold e; ring
  have hRP := Nat.mul_le_mul_right P (Nat.le_self_pow (by decide : 2 ≠ 0) R)
  have ud' := ud.trans (Nat.mul_le_mul_right e (Nat.sub_le N 1))
  rw [budget,h,add_mul,add_mul,mul_assoc b,mul_right_comm c,mul_right_comm d]
  refine add_mem (add_mem ?_ ?_) ?_
  · exact scaled_mono (by rw [mul_assoc 4]; omega) (scaled_mul ub hb)
  · have deg : (σ (c*Q)).natDegree ≤ N*e + R*P := by
      rw [map_mul]
      exact natDegree_mul_le.trans (Nat.add_le_add uc dQ)
    exact scaled_mono (by omega) (scaled_mul deg (scaled_gen ht))
  · have deg : (σ (d*Q)).natDegree ≤ N*e + R*P := by
      rw [map_mul]
      exact natDegree_mul_le.trans (Nat.add_le_add ud' dQ)
    exact scaled_mono (by rw [mul_assoc 2]; omega) (scaled_mul deg hD)

#print axioms restore_moment
end Buchi.S11
