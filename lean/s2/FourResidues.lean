import Mathlib

namespace Buchi.S2

/-- An odd square is one modulo eight. An even square is zero modulo four. -/
private theorem square_cases (d z : ℤ) :
    (∃ n : ℤ, d * z^2 = d + 8*n) ∨ (∃ n : ℤ, d * z^2 = 4*n) := by
  by_cases hz : z % 2 = 0
  · right
    obtain ⟨m,rfl⟩ : ∃ m : ℤ, z = 2*m := ⟨z/2,by omega⟩
    exact ⟨d*m^2,by ring⟩
  left
  rcases (show z = 4*(z/4)+1 ∨ z = 4*(z/4)+3 by omega) with h|h
  · obtain ⟨m,rfl⟩ : ∃ m : ℤ, z = 4*m+1 := ⟨_,h⟩
    exact ⟨d*(2*m^2+m),by ring⟩
  · obtain ⟨m,rfl⟩ : ∃ m : ℤ, z = 4*m+3 := ⟨_,h⟩
    exact ⟨d*(2*m^2+3*m+1),by ring⟩

private theorem odd_entry {t d z : ℤ} (h : t = d*z^2) (ht : t % 2 = 1) :
    ∃ n : ℤ, t = d + 8*n := by
  rcases square_cases d z with ⟨n,hn⟩ | ⟨n,hn⟩
  · exact ⟨n,h.trans hn⟩
  · omega

private theorem even_entry {t d z : ℤ} (h : t = d*z^2) (ht : t % 2 = 0)
    (hd : d % 2 = 1) : t % 4 = 0 := by
  rcases square_cases d z with ⟨n,hn⟩ | ⟨n,hn⟩ <;> omega

private theorem two_values {b c x y z : ℤ}
    (hx : x = b ∨ x = c) (hy : y = b ∨ y = c) (hz : z = b ∨ z = c) :
    x = y ∨ x = z ∨ y = z := by
  rcases hx with rfl|rfl <;> omega

private theorem step_four {A B b c : ℤ} {d z : Fin 5 → ℤ}
    (hp : A % 2 = 1 ∨ B % 2 = 1)
    (he : ∀ i, A + (i.val : ℤ)*B = d i * (z i)^2)
    (hd : ∀ i, d i = b ∨ d i = c) : B % 4 = 0 := by
  have e₀ := he 0
  have e₁ := he 1
  have e₂ := he 2
  have e₃ := he 3
  have e₄ := he 4
  norm_num at e₀ e₁ e₂ e₃ e₄
  by_cases hB : B % 2 = 1
  · by_cases hA : A % 2 = 1
    · obtain ⟨u,hu⟩ := odd_entry e₀ hA
      obtain ⟨v,hv⟩ := odd_entry e₂ (by omega)
      obtain ⟨w,hw⟩ := odd_entry e₄ (by omega)
      have := two_values (hd 0) (hd 2) (hd 4)
      omega
    · obtain ⟨v,hv⟩ := odd_entry e₁ (by omega)
      obtain ⟨w,hw⟩ := odd_entry e₃ (by omega)
      have ho (i : Fin 5) : d i % 2 = 1 := by
        have := two_values (hd 1) (hd 3) (hd i)
        omega
      have e₀' := even_entry e₀ (by omega) (ho 0)
      have e₂' := even_entry e₂ (by omega) (ho 2)
      omega
  obtain ⟨u,hu⟩ := odd_entry e₀ (by omega)
  obtain ⟨v,hv⟩ := odd_entry e₁ (by omega)
  obtain ⟨w,hw⟩ := odd_entry e₂ (by omega)
  have := two_values (hd 0) (hd 1) (hd 2)
  omega

private theorem repeat_two {t B x y m n : ℤ}
    (ht : t % 2 = 1) (hB : B % 4 = 0)
    (hx : t = x + 8*m) (hy : t + 2*B = y + 8*n)
    (h₁ : |x| ≤ 4) (h₂ : |y| ≤ 4) : x = y := by
  rw [abs_le] at h₁ h₂
  omega

private theorem divisor_two {x : ℤ} (hx : x ∣ 2) : -2 ≤ x ∧ x ≤ 2 := by
  have h₁ := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hx
  have h₂ := Int.le_of_dvd (by decide : (0 : ℤ) < 2) (neg_dvd.mpr hx)
  omega

/-- Two possible signed parts on a primitive progression of five squares
    coincide if each part divides the gaps between its occurrences. -/
theorem four_residues (A B b c : ℤ) (d z : Fin 5 → ℤ)
    (hp : A % 2 = 1 ∨ B % 2 = 1)
    (he : ∀ i, A + (i.val : ℤ)*B = d i * (z i)^2)
    (hd : ∀ i, d i = b ∨ d i = c) (hb : b ∈ Set.range d) (hc : c ∈ Set.range d)
    (hb' : |b| ≤ 4) (hc' : |c| ≤ 4)
    (hdv : ∀ i j, d i = d j → d i ∣ (j.val : ℤ) - i.val) : b = c := by
  have hB := step_four hp he hd
  have hA : A % 2 = 1 := by omega
  have hsize (i : Fin 5) : |d i| ≤ 4 := by
    rcases hd i with hi|hi <;> rw [hi] <;> assumption
  have e₀ := he 0
  have e₁ := he 1
  have e₂ := he 2
  have e₃ := he 3
  have e₄ := he 4
  norm_num at e₀ e₁ e₂ e₃ e₄
  obtain ⟨u,hu⟩ := odd_entry e₀ hA
  obtain ⟨v,hv⟩ := odd_entry e₁ (by omega)
  obtain ⟨w,hw⟩ := odd_entry e₂ (by omega)
  obtain ⟨r,hr⟩ := odd_entry e₃ (by omega)
  obtain ⟨s,hs⟩ := odd_entry e₄ (by omega)
  have h02 := repeat_two hA hB hu hw (hsize 0) (hsize 2)
  have h13 := repeat_two (n := r) (by omega) hB hv (by omega) (hsize 1) (hsize 3)
  have h24 := repeat_two (n := s) (by omega) hB hw (by omega) (hsize 2) (hsize 4)
  have d0 := divisor_two (x := d 0) (by simpa using hdv 0 2 h02)
  have d1 := divisor_two (x := d 1) (by simpa using hdv 1 3 h13)
  have h01 : d 0 = d 1 := by omega
  have hconst (i : Fin 5) : d i = d 0 := by
    fin_cases i <;> simp [← h24, ← h13, ← h02, ← h01]
  obtain ⟨i,rfl⟩ := hb
  obtain ⟨j,rfl⟩ := hc
  exact (hconst i).trans (hconst j).symm

#print axioms four_residues

end Buchi.S2
