import MeanRatio
import MeanBox
import MeanScale

namespace Buchi.S6.Mean
open Buchi.S6.Lattice Buchi.S6.Tail

private theorem box_card_le {α : Type} (D : Finset (α → ℕ)) (S T : Finset α) (u v : ℕ) :
    (boxSet D S T u v).card ≤ D.card := by
  unfold boxSet
  exact Finset.card_filter_le D (fun a => (∀ i ∈ S, a i ≤ u) ∧ ∀ i ∈ T, a i ≤ v)

private theorem box_le (n u v : ℕ) : boxCount n u v ≤ (n+42).choose 42 :=
  (box_card_le (dots n) front frontᶜ u v).trans (dots_card n).le

private theorem compare_counts {a b l u A B K : ℕ} {c : ℝ}
    (ha : 0 < a) (hab : (b:ℝ) ≤ (1+1/10^20)*a)
    (hk : 0 < K) (hA : a ≤ A*K) (hA' : A*K ≤ b)
    (hl : l ≤ B*K) (hu : B*K ≤ u) (hla : l ≤ a)
    (hlc : |(l:ℝ)/a - c| ≤ 1/10^18) (huc : |(u:ℝ)/b - c| ≤ 1/10^18) :
    |(B:ℝ) - (A:ℝ)*c| ≤ (A:ℝ) / 10^16 := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast (ha.trans_le (hA.trans hA'))
  have h₀ : (0:ℝ) ≤ (l:ℝ)/a := by positivity
  have h₁ : (l:ℝ)/a ≤ 1 := (div_le_one ha').mpr (by exact_mod_cast hla)
  have hc : |c| ≤ 2 := by
    rw [abs_le] at hlc ⊢
    constructor <;> linarith only [hlc, h₀, h₁]
  refine sandwich (K := (K:ℝ)) ha' hab (by exact_mod_cast hA) (by exact_mod_cast hA')
    (by exact_mod_cast hk) hc ?_ ?_
  · refine le_trans ?_ (show (l:ℝ) ≤ (B:ℝ)*K by exact_mod_cast hl)
    exact (le_div_iff₀ ha').mp (by linarith only [(abs_le.mp hlc).1])
  · refine le_trans (show (B:ℝ)*K ≤ u by exact_mod_cast hu) ?_
    exact (div_le_iff₀ hb').mp (by linarith only [(abs_le.mp huc).2])

/-- Transfer the two unweighted box probabilities to the weighted lattice
without assuming a normalized CDF estimate for the lattice itself. -/
theorem compare_grid (p : ℕ) [Fact p.Prime] (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (A B K : ℕ) (hk : 0 < K) (ha : (size p+42).choose 42 ≤ A*K)
    (hb : A*K ≤ (size p+882*p^21+42).choose 42)
    (hl : boxCount (size p) ⌊x*mesh p⌋₊ ⌊y*mesh p⌋₊ ≤ B*K)
    (hu : B*K ≤ boxCount (size p + 882*p^21) (⌊x*mesh p⌋₊+42*p^21) (⌊y*mesh p⌋₊+42*p^21)) :
    |(B:ℝ) - (A:ℝ)*Strips.jointCDF x y| ≤ (A:ℝ) / 10^16 := by
  obtain ⟨hn, hs, hscale⟩ := scale p
  have hm := Nat.le_add_right (size p) (882*p^21)
  have hr := card_ratio hn hm (by rw [Nat.add_sub_cancel_left]; exact hs)
  refine compare_counts (Nat.choose_pos (by omega)) hr hk ha hb hl hu (box_le ..) ?_ ?_
  · exact box_bound (mesh_huge p) (hscale _ le_rfl hm) hx hy
      (scale_arg p x hx 0 (Nat.zero_le _)) (scale_arg p y hy 0 (Nat.zero_le _))
  · exact box_bound (mesh_huge p) (hscale _ hm le_rfl) hx hy
      (scale_arg p x hx _ le_rfl) (scale_arg p y hy _ le_rfl)

#print axioms compare_grid
end Buchi.S6.Mean
