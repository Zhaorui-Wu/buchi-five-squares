import MeanSort
import TailCoords

/-! Separate sorting of the two blocks of 21 positive slots. -/
open Finset Buchi.S6.Tail Buchi.S6.MeanSort
namespace Buchi.S6.Mean
noncomputable section

abbrev Perms := Equiv.Perm (Fin 21) × Equiv.Perm (Fin 21)

private def fstPos : Fin 21 ↪ Fin 42 where
  toFun i := ⟨i.val, by omega⟩
  inj' _ _ h := Fin.ext (congrArg (fun i : Fin 42 => i.val) h)

private def sndPos : Fin 21 ↪ Fin 42 where
  toFun i := ⟨i.val + 21, by omega⟩
  inj' _ _ h := Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

private def link (x y : Fin 21 → ℕ) : Vec := fun i =>
  if h : i.val < 21 then x ⟨i.val,h⟩ else y ⟨i.val-21,by omega⟩

private theorem fstVal (i : Fin 21) : (fstPos i).val = i.val := rfl
private theorem sndVal (i : Fin 21) : (sndPos i).val = i.val + 21 := rfl

private theorem link_fst (x y : Fin 21 → ℕ) : link x y ∘ fstPos = x := by
  funext i
  simp [Function.comp,link,fstVal]

private theorem link_snd (x y : Fin 21 → ℕ) : link x y ∘ sndPos = y := by
  funext i
  simp [Function.comp,link,sndVal]

private theorem link_comp (v : Vec) : link (v ∘ fstPos) (v ∘ sndPos) = v := by
  funext i
  unfold link
  split
  · rfl
  · rw [Function.comp_apply]
    apply congrArg v
    apply Fin.ext
    rw [sndVal]
    exact Nat.sub_add_cancel (by omega : 21 ≤ i.val)

private theorem map_fst : front = univ.map fstPos := by
  ext i
  simp only [front, mem_filter, mem_univ, true_and, mem_map]
  constructor
  · intro h
    exact ⟨⟨i.val,h⟩,rfl⟩
  · rintro ⟨j,rfl⟩
    exact j.isLt

private theorem map_snd : frontᶜ = univ.map sndPos := by
  ext i
  simp only [front, mem_compl, mem_filter, mem_univ, true_and, mem_map, not_lt]
  constructor
  · intro h
    exact ⟨⟨i.val-21,by omega⟩,Fin.ext (Nat.sub_add_cancel h)⟩
  · rintro ⟨j,rfl⟩
    exact Nat.le_add_left 21 j.val

def pairEnc (v : Vec) : Perms × Vec :=
  let l := encode (v ∘ fstPos)
  let r := encode (v ∘ sndPos)
  ((l.1,r.1),link l.2 r.2)

def pairDec (d : Perms × Vec) : Vec :=
  link (decode (d.1.1, d.2 ∘ fstPos)) (decode (d.1.2, d.2 ∘ sndPos))

theorem pairDec_enc (v : Vec) : pairDec (pairEnc v) = v := by
  simp only [pairEnc, pairDec, link_fst, link_snd, Prod.mk.eta, decode_encode, link_comp]

theorem pairEnc_inj : Function.Injective pairEnc :=
  Function.LeftInverse.injective pairDec_enc

theorem pairEnc_dec (d : Perms × Vec) (h : ∀ i, 0 < d.2 i) :
    pairEnc (pairDec d) = d := by
  have hl := encode_decode (d.1.1,d.2 ∘ fstPos) (fun i => h (fstPos i))
  have hr := encode_decode (d.1.2,d.2 ∘ sndPos) (fun i => h (sndPos i))
  simp only [pairEnc, pairDec, link_fst, link_snd, hl, hr, link_comp, Prod.mk.eta]

theorem pairDec_inj : Set.InjOn pairDec {d | ∀ i, 0 < d.2 i} := by
  intro d hd e he h
  exact (pairEnc_dec d hd).symm.trans ((congrArg pairEnc h).trans (pairEnc_dec e he))

theorem pair_sum (d : Perms × Vec) : (∑ i, pairDec d i) = ∑ i, d.2 i * level i := by
  have h₁ (i : Fin 21) : level (fstPos i) = i.val+1 := by simp [level, fstVal]
  have h₂ (i : Fin 21) : level (sndPos i) = i.val+1 := by
    rw [level, ite_eq_right (show ¬(sndPos i).val < 21 by rw [sndVal]; omega), sndVal]
    omega
  rw [← sum_add_sum_compl front (pairDec d), ← sum_add_sum_compl front (fun i => d.2 i * level i)]
  rw [map_snd, map_fst, sum_map, sum_map, sum_map, sum_map]
  apply congrArg₂ (· + ·)
  · change (∑ i, (pairDec d ∘ fstPos) i) = _
    rw [pairDec, link_fst, sum_decode]
    apply sum_congr rfl
    intro i _
    rw [h₁, Nat.mul_comm]
    rfl
  · change (∑ i, (pairDec d ∘ sndPos) i) = _
    rw [pairDec, link_snd, sum_decode]
    apply sum_congr rfl
    intro i _
    rw [h₂, Nat.mul_comm]
    rfl

theorem pair_front (d : Perms × Vec) : front.sup (pairDec d) = ∑ i ∈ front, d.2 i := by
  rw [map_fst, sup_map, sum_map, pairDec, link_fst, max_decode]
  rfl

theorem pair_back (d : Perms × Vec) : frontᶜ.sup (pairDec d) = ∑ i ∈ frontᶜ, d.2 i := by
  rw [map_snd, sup_map, sum_map, pairDec, link_snd, max_decode]
  rfl

#print axioms pairDec_enc
#print axioms pairDec_inj
#print axioms pair_sum
#print axioms pair_front
#print axioms pair_back

end
end Buchi.S6.Mean
