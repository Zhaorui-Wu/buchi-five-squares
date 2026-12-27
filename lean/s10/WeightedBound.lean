import Counting
import LocalJets
import FixedSelectors
import GlobalRank
import Interpolation
import JetRank
import JetTrunc

open scoped Polynomial
open MvPolynomial
open Buchi.Interpolation
namespace Buchi.S10
variable {ι k F Q : Type} [Field k] [Fintype ι] [Fintype F] [Fintype Q]
local notation "R" => MvPolynomial ι k

/-- Integer-weight form of (10.1) with a nonzero elimination polynomial.
No finiteness assumption on the fibres over the distinguished coordinate. -/
theorem weighted_bound (b c : ι → ℕ) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (D s : ℕ) (hs : 0 < s) (hw : ∀ i, s * b i ≤ D * c i)
    (f : F → R) (hf : ∀ j, f j ∈ globalB k b D)
    (e : Q → R ≃ₐ[k] R)
    (hE : ∀ q i, (e q).symm (X i) ∈ globalB k b (b i))
    (contact : ∀ q j, f j ∈ jetIdeal c (e q) s)
    (x : R) (a : Q → k) (ha : Function.Injective a)
    (center : ∀ q, constantCoeff (e q (x - algebraMap k R (a q))) = 0)
    (g : k[X]) (hg : g ≠ 0) (hi : Polynomial.aeval x g ∈ Ideal.span (Set.range f)) :
    (Fintype.card Q * ∏ i, b i) * s^(Fintype.card ι) ≤
      (∏ i,c i) * D^(Fintype.card ι) := by
  classical
  let J := fun q m => jetIdeal c (e q) (m*s)
  obtain ⟨E,hsep⟩ := fixed_selectors _ J x a ha g hg hi
    (fun q m => jet_nil hc (center q) (m*s))
  obtain ⟨H,he⟩ := global_exists b E
  have interp := interpolate (fun d => (globalB k b d : Set R)) J f E D H
    (fun d => (globalB k b d).zero_mem)
    (fun d _ _ => (globalB k b d).add_mem) (global_mul b) hf he
    (fun q => by simp [J,jet_zero])
    (fun q m j y hy => by
      change y * f j ∈ jetIdeal c (e q) ((m+1)*s)
      rw [Nat.succ_mul]
      exact jet_mul hy (contact q j))
    (fun m q y => global_trunc b c (e q) (hE q) D s hs hw m y) hsep
  apply jet_count b c hb hc _ s D H hs
  intro m hm
  have pos := Nat.mul_pos hm hs
  let _ : Finite (small c (m*s-1)) := small_finite c hc _
  let _ := Fintype.ofFinite (small c (m*s-1))
  choose L hL hv using fun q => local_coeff_map c hc (m*s-1) (e q)
  obtain ⟨hfin,hr⟩ := global_rank (k:=k) b hb (m*D+H)
  let _ : Module.Finite k (globalB k b (m*D+H)) := hfin
  rw [← hr,Nat.card_eq_fintype_card]
  refine jetRank (globalB k b (m*D+H)) (fun q => J q m) L hL ?_ (interp m)
  intro q y hy
  exact hv q y fun u hu => (Nat.sub_lt pos Nat.one_pos).trans_le (jet_mem_iff.mp hy u hu)

#print axioms weighted_bound
end Buchi.S10
