import Mathlib

/- The degree overhead is paid just once, even as the jet depth increases.
   B d : polynomials of b-degree ≤ d.  J q m : terms of local c-weight ≥ m*s. -/
namespace Buchi.Interpolation
variable {R Q F : Type} [CommRing R] [Fintype Q] [Fintype F] [DecidableEq Q]

theorem interpolate (B : ℕ → Set R) (J : Q → ℕ → Ideal R)
    (f : F → R) (E : Q → R) (D C : ℕ)
    (zeroB : ∀ d, (0 : R) ∈ B d)
    (addB : ∀ d x y, x ∈ B d → y ∈ B d → x + y ∈ B d)
    (mulB : ∀ d e x y, x ∈ B d → y ∈ B e → x * y ∈ B (d + e))
    (hf : ∀ j, f j ∈ B D) (he : ∀ q, E q ∈ B C)
    (base : ∀ q, J q 0 = ⊤)
    (step : ∀ q m j x, x ∈ J q m → x * f j ∈ J q (m+1))
    (trunc : ∀ m q a, ∃ t ∈ B (m*D), a - t ∈ J q m)
    (sep : ∀ m q p, E p - (if p = q then 1 else 0) ∈
      Ideal.span (Set.range f) ⊔ J q m)
    (m : ℕ) (a : Q → R) :
    ∃ g ∈ B (m*D+C), ∀ q, a q - g ∈ J q m := by
  classical
  have sums {ι : Type} [Fintype ι] (d : ℕ) (v : ι → R) (hv : ∀ i, v i ∈ B d) :
      ∑ i, v i ∈ B d :=
    Finset.sum_induction v (fun x => x ∈ B d) (addB d) (zeroB d) (fun i _ => hv i)
  induction m generalizing a with
  | zero => exact ⟨0, zeroB _, fun q => by simp [base]⟩
  | succ m ih =>
    choose t ht hres using fun q => trunc (m+1) q (a q)
    let u := ∑ p, t p * E p
    have hu : u ∈ B ((m+1)*D+C) := sums _ _ (fun p => mulB _ _ _ _ (ht p) (he p))
    have lift (q : Q) : ∃ w : F → R, a q - u - ∑ j, w j * f j ∈ J q (m+1) := by
      let L : Ideal R := Ideal.span (Set.range f) ⊔ J q (m+1)
      have hx : u - t q ∈ L := by
        have h : (∑ p, t p * (E p - (if p = q then 1 else 0))) ∈ L :=
          L.sum_mem (fun p _ => L.mul_mem_left _ (sep _ q p))
        simpa [mul_sub, Finset.sum_sub_distrib, u] using h
      have hy : a q - t q ∈ L := (le_sup_right : J q (m+1) ≤ L) (hres q)
      have hz : a q - u ∈ L := by simpa using L.sub_mem hy hx
      obtain ⟨x, hx', y, hy', hxy⟩ := Submodule.mem_sup.mp hz
      obtain ⟨w, hw⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx'
      exact ⟨w, by rw [hw, ← hxy, add_sub_cancel_left]; exact hy'⟩
    choose w hw using lift
    choose v hv herr using fun j => ih (fun q => w q j)
    refine ⟨u + ∑ j, v j * f j, addB _ _ _ hu ?_, ?_⟩
    · rw [Nat.succ_mul, Nat.add_right_comm]
      exact sums _ _ (fun j => mulB _ _ _ _ (hv j) (hf j))
    · intro q
      have h : (∑ j, (w q j - v j) * f j) ∈ J q (m+1) :=
        (J q (m+1)).sum_mem (fun j _ => step q m j _ (herr j q))
      simp only [sub_mul, Finset.sum_sub_distrib] at h
      convert (J q (m+1)).add_mem (hw q) h using 1
      abel

#print axioms interpolate
end Buchi.Interpolation
