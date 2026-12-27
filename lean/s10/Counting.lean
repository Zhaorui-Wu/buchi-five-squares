import JetCount
import PlainCount
import Leading
namespace Buchi.S10

theorem jet_count {ι : Type} [Fintype ι] (b c : ι → ℕ)
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (N s D C : ℕ) (hs : 0 < s)
    (h : ∀ m : ℕ, 0 < m → N * Nat.card (small c (m*s-1)) ≤ Nat.card (small b (m*D+C))) :
    (N*(∏ i,b i))*s^(Fintype.card ι) ≤ (∏ i,c i)*D^(Fintype.card ι) := by
  let n := Fintype.card ι
  let r := ∑ i, (b i-1)
  apply leading n s D (C+r+n)
  intro m hm
  have lo := (plain_lower ι (m*s-1)).trans
    (Nat.mul_le_mul_left _ (small_lower c hc (m*s-1)))
  rw [Nat.sub_add_cancel (Nat.mul_pos hm hs)] at lo
  have hi := (Nat.mul_le_mul_left n.factorial (small_upper b hb (m*D+C))).trans
    (plain_upper ι _)
  let B := ∏ i, b i
  let T := ∏ i, c i
  calc
    _ ≤ (N*B) * (n.factorial * (Nat.card (small c (m*s-1)) * T)) :=
      Nat.mul_le_mul_left _ lo
    _ = T * (n.factorial * ((N * Nat.card (small c (m*s-1))) * B)) := by ac_rfl
    _ ≤ T * (n.factorial * (Nat.card (small b (m*D+C)) * B)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (h m hm)))
    _ ≤ T * (m*D+C+r+n)^n := Nat.mul_le_mul_left _ hi
    _ = _ := by simp only [Nat.add_assoc]; rfl

#print axioms jet_count
end Buchi.S10
