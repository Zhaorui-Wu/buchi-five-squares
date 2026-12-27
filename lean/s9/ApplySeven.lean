import ClearedSurvival
import Constants

open Polynomial
namespace Buchi.S9
noncomputable section
variable {S : Type} [CommRing S]
/-- Span with a degree cutoff on the multipliers only, as in (7.1). -/
def scaledSpan (σ : S →+* S[X]) (s : Set S) (d : ℕ) : AddSubmonoid S :=
  AddSubmonoid.closure {x | ∃ g ∈ s, ∃ u, x = u*g ∧ (σ u).natDegree ≤ d}

theorem scaled_mul {σ : S →+* S[X]} {s : Set S} {u x : S} {d e : ℕ}
    (hu : (σ u).natDegree ≤ d) (hx : x ∈ scaledSpan σ s e) :
    u*x ∈ scaledSpan σ s (d+e) := by
  unfold scaledSpan at hx
  induction hx using AddSubmonoid.closure_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | mem a ha =>
    obtain ⟨g,hg,v,rfl,hv⟩ := ha
    rw [← mul_assoc]
    exact AddSubmonoid.subset_closure ⟨g,hg,u*v,rfl,by
      rw [map_mul]
      exact natDegree_mul_le.trans (Nat.add_le_add hu hv)⟩

variable {k : Type} [Field k] (p : ℕ)
local notation "P₉" => p ^ 21
local notation "R₉" => BuchiS8.R
local notation "A₉" => BuchiS8.A

def poweredPlane (k : Type) [Field k] (p : ℕ) : k[X][X] →+* PairSlots k 21 :=
  (planeLift k p).comp (mapRingHom (expand k (p^21)).toRingHom)

/-- Apply the single common clearing polynomial of (7.1) to the whole
bounded sum, retaining enough room in the final multiplier space. -/
theorem apply_seven (φ : PairSlots k 21 →+* S) (σ : S →+* S[X]) (s : Set S)
    (hφ : ∀ v, (σ (φ v)).natDegree ≤ (pairScale k 21 p v).natDegree)
    (U : k[X][X]) (T : Set (PairSlots k 21))
    (h7 : ∀ t ∈ T, φ (poweredPlane k p U * t) ∈ scaledSpan σ s (2^50*A₉*P₉))
    (B : k[X][X]) (hB : planeLift k p (curveStar P₉ B) ∈
      bounded (pairScale k 21 p) T (R₉^27*P₉)) :
    φ (poweredPlane k p (U * B)) ∈ scaledSpan σ s ((R₉^27+2^50*A₉)*P₉) := by
  rw [map_mul (poweredPlane k p), Nat.add_mul]
  change poweredPlane k p B ∈ _ at hB
  unfold bounded at hB
  generalize poweredPlane k p B = x at hB ⊢
  induction hB using AddSubmonoid.closure_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add,map_add]; exact add_mem ha hb
  | mem a ha =>
    obtain ⟨t,ht,v,rfl,hv⟩ := ha
    rw [mul_left_comm,map_mul]
    exact scaled_mul ((hφ v).trans ((Nat.le_add_right _ _).trans hv)) (h7 t ht)

#print axioms apply_seven
end
end Buchi.S9
