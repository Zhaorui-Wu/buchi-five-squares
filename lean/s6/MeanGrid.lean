import MeanUnits
import MeanPair
import TailGrid

namespace Buchi.S6.Mean
open Buchi.S6.Tail Buchi.S6.Lattice
noncomputable section

def withPerm {α β : Type} [Fintype α] (s : Finset β) : Finset (α × β) :=
  Finset.univ ×ˢ s

theorem mem_withPerm {α β : Type} [Fintype α] (s : Finset β) (d : α × β) :
    d ∈ withPerm s ↔ d.2 ∈ s := by
  rw [withPerm, Finset.mem_product, and_iff_right (Finset.mem_univ _)]

-- The argument uses only finiteness, never a list of (21!)² permutations.
local instance : Fintype Perms := Fintype.ofFinite Perms

def fibres (p : ℕ) : Finset (Perms × Vec) := withPerm (cells p)

private theorem pair_mem {α β : Type} (s : Finset α) (t : Finset β) (d : α × β) :
    d ∈ s ×ˢ t ↔ d.1 ∈ s ∧ d.2 ∈ t := Finset.mem_product

theorem mem_fibres (p : ℕ) (d : Perms × Vec) : d ∈ fibres p ↔ d.2 ∈ cells p :=
  mem_withPerm (cells p) d

theorem fibres_pos (p : ℕ) [Fact p.Prime] : 0 < (fibres p).card :=
  Finset.card_pos.mpr ⟨(1, (splitGap p 0).2),
    (mem_fibres p (1, (splitGap p 0).2)).mpr (splitGap_cells p 0)⟩

def encodePoint (p : ℕ) (v : Vec) : Vec × (Perms × Vec) :=
  let d := pairEnc v
  let z := splitGap p d.2
  (z.1,d.1,z.2)

def decodePoint (p : ℕ) (d : Vec × (Perms × Vec)) : Vec :=
  pairDec (d.2.1,mergeGap p (d.1,d.2.2))

theorem encodePoint_inj (p : ℕ) [Fact p.Prime] : Function.Injective (encodePoint p) := by
  intro a b h
  have he := congrArg (fun d : Vec × (Perms × Vec) => (d.1,d.2.2)) h
  change splitGap p (pairEnc a).2 = splitGap p (pairEnc b).2 at he
  apply pairEnc_inj
  exact Prod.ext (congrArg (fun d : Vec × (Perms × Vec) => d.2.1) h) (splitGap_inj p he)
theorem upper_inj (p : ℕ) [Fact p.Prime] {s : Finset Vec} :
    Set.InjOn (decodePoint p) (↑(s ×ˢ fibres p) : Set (Vec × (Perms × Vec))) := by
  intro a ha b hb h
  have hr (d : Vec × (Perms × Vec)) (hd : d ∈ (s ×ˢ fibres p)) : d.2.2 ∈ cells p :=
    (mem_fibres p d.2).mp ((pair_mem s (fibres p) d).mp hd).2
  have he : (a.2.1,mergeGap p (a.1,a.2.2)) = (b.2.1,mergeGap p (b.1,b.2.2)) :=
    @pairDec_inj (a.2.1,mergeGap p (a.1,a.2.2)) (mergeGap_pos p (a.1,a.2.2))
      (b.2.1,mergeGap p (b.1,b.2.2)) (mergeGap_pos p (b.1,b.2.2)) h
  have hg : (a.1,a.2.2) = (b.1,b.2.2) :=
    mergeGap_inj p (hr a ha) (hr b hb) (congrArg Prod.snd he)
  have h1 := congrArg Prod.fst hg
  have h2 := congrArg Prod.fst he
  have h3 := congrArg Prod.snd hg
  exact Prod.ext h1 (Prod.ext h2 h3)

theorem enc_sum (v : Vec) : (∑ i, (pairEnc v).2 i * level i) = ∑ i, v i := by
  rw [← pair_sum, pairDec_enc]
theorem enc_front (v : Vec) : (∑ i ∈ front, (pairEnc v).2 i) = front.sup v := by
  rw [← pair_front, pairDec_enc]
theorem enc_back (v : Vec) : (∑ i ∈ frontᶜ, (pairEnc v).2 i) = frontᶜ.sup v := by
  rw [← pair_back, pairDec_enc]

end
end Buchi.S6.Mean
