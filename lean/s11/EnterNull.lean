import DepthThree
import NullStep

open Polynomial Buchi.S9
namespace Buchi.S11
variable {k S L ι : Type} [Field k] [CommRing S] [Algebra k S] [Field L]

/-- Both filtered tests are contained in the corresponding recursion with
one signed divisor and any number of unit positions. Discrepancies are
kept separate from the null subspaces. -/
theorem enter_null (σ : S →+* S[X]) (s : Set S) (b : S →+* L)
    (T X Y : S) (g h K k' P : ℕ) (w : S → ℝ) (cap : ℝ)
    (N A D W W' : Submodule k S) (U V : ι → S)
    (hk : h ≤ k') (hs : ∀ x ∈ s, x ∈ A ⊔ N)
    (hA : ∀ x ∈ A, b x = 0)
    (hD : ∀ x, (σ x).natDegree ≤ k'*P → x ∈ D)
    (hW : ∀ x, w x ≤ cap → x ∈ W)
    (hW' : ∀ x, w x ≤ K*(w X + w Y) - 1 → x ∈ W')
    (hU : ∀ j, U j = 1 ∨ U j = T^g ∨ U j = -(T^g))
    (hV : ∀ j, V j = 1 ∨ V j = (X*Y)^K ∨ V j = -((X*Y)^K))
    (hx : let t := stepTwo σ s T g h P w cap
          ∃ x ∈ t ∪ last σ t X Y K k' P w, b x ≠ 0) :
    ∃ x ∈ advance (advance N A D W U) A D W' V, b x ≠ 0 := by
  let t := stepTwo σ s T g h P w cap
  let N' := advance N A D W U
  let N'' := advance N' A D W' V
  have hh := Nat.mul_le_mul_right P hk
  have hd (x) (d : (σ x).natDegree ≤ h*P) := hD x (d.trans hh)
  have h1 : (1 : S) ∈ D := hD 1 (by simp)
  have hin : N ≤ N' := le_sup_left
  have hin' : N' ≤ N'' := le_sup_left
  have h2 (x) (h : x ∈ t) : x ∈ A ⊔ N' := by
    rcases h with h | ⟨hh',dg,c⟩
    · exact (sup_le_sup_left hin A : A ⊔ N ≤ A ⊔ N') (hs x h)
    · exact (le_sup_right : N' ≤ A ⊔ N')
        (advance_signed σ s N A D W U _ _ h1 hs hd hU hh' (hd _ dg) (hW _ c))
  obtain ⟨x,hx,hb⟩ := hx
  rcases hx with ht | ⟨hp,dg,c⟩
  · obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (h2 x ht)
    refine ⟨z,hin' hz,?_⟩
    rw [← he,map_add,hA y hy,zero_add] at hb
    exact hb
  · exact ⟨x,advance_signed σ t N' A D W' V _ _ h1 h2 hD hV hp (hD _ dg) (hW' _ c),hb⟩

#print axioms enter_null
end Buchi.S11
