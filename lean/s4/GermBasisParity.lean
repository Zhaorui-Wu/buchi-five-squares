import GermEven

/-! At a physical specialization, both radicands have even order away
from the explicit element 2αβ(α-β). The identities are valid independently
in the two rings of integers, so no comparison of ramification indices
is needed. -/
open IsDedekindDomain
namespace Buchi.S4
noncomputable section
variable {A : Type} [CommRing A] [IsDedekindDomain A]

private def ord (p : HeightOneSpectrum A) (x : A) : ℕ :=
  multiplicity p.asIdeal (Ideal.span {x})

private theorem ord_mul (p : HeightOneSpectrum A) {x y : A} (h : x*y ≠ 0) :
    ord p (x*y) = ord p x + ord p y := by
  unfold ord
  rw [← Ideal.span_singleton_mul_span_singleton]
  apply multiplicity_mul p.prime
  apply FiniteMultiplicity.of_not_isUnit p.prime.not_isUnit
  rw [Ideal.span_singleton_mul_span_singleton,Ideal.zero_eq_bot]
  exact mt Ideal.span_singleton_eq_bot.mp h

private theorem ord_zero {p : HeightOneSpectrum A} {x : A} (h : x ∉ p.asIdeal) :
    ord p x = 0 := by
  apply multiplicity_eq_zero_of_not_dvd
  rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
  exact h

omit [IsDedekindDomain A] in
private theorem good_factors {a b : A} {p : HeightOneSpectrum A}
    (hp : ¬Ideal.span {2*a*b*(a-b)} ≤ p.asIdeal) :
    2 ∉ p.asIdeal ∧ a ∉ p.asIdeal ∧ b ∉ p.asIdeal ∧ a-b ∉ p.asIdeal := by
  rw [Ideal.span_singleton_le_iff_mem] at hp
  simp only [p.isPrime.mul_mem_iff_mem_or_mem,not_or] at hp
  exact ⟨hp.1.1.1,hp.1.1.2,hp.1.2,hp.2⟩

private theorem cubic_parity (x a b y : A) (hy : y ≠ 0) (he : y^2 = x*(x-a)*(x-b))
    (p : HeightOneSpectrum A) (hp : ¬Ideal.span {2*a*b*(a-b)} ≤ p.asIdeal) :
    Even (ord p x) ∧ Even (ord p (x-a)) := by
  obtain ⟨_,ha,hb,hab⟩ := good_factors hp
  have ht : x*(x-a)*(x-b) ≠ 0 := he ▸ pow_ne_zero 2 hy
  have hxa : x*(x-a) ≠ 0 := left_ne_zero_of_mul ht
  have hm := congrArg (ord p) he
  rw [sq,ord_mul p (mul_ne_zero hy hy),ord_mul p ht,ord_mul p hxa] at hm
  constructor
  · by_cases hx : x ∈ p.asIdeal
    · have h₁ : x-a ∉ p.asIdeal := fun h => ha (by simpa using p.asIdeal.sub_mem hx h)
      have h₂ : x-b ∉ p.asIdeal := fun h => hb (by simpa using p.asIdeal.sub_mem hx h)
      rw [ord_zero h₁,ord_zero h₂,add_zero,add_zero] at hm
      exact ⟨_,hm.symm⟩
    · rw [ord_zero hx]; exact ⟨0,rfl⟩
  · by_cases hx : x-a ∈ p.asIdeal
    · have h₁ : x ∉ p.asIdeal := fun h => ha (by simpa using p.asIdeal.sub_mem h hx)
      have h₂ : x-b ∉ p.asIdeal := by
        intro h
        apply hab
        rw [show a-b = (x-b)-(x-a) by ring]
        exact p.asIdeal.sub_mem h hx
      rw [ord_zero h₁,ord_zero h₂,zero_add,add_zero] at hm
      exact ⟨_,hm.symm⟩
    · rw [ord_zero hx]; exact ⟨0,rfl⟩

theorem first_radical_even (x a b y : A) (hy : y ≠ 0) (he : y^2 = x*(x-a)*(x-b))
    (p : HeightOneSpectrum A) (hp : ¬Ideal.span {2*a*b*(a-b)} ≤ p.asIdeal) :
    Even (multiplicity p.asIdeal (Ideal.span {a*x})) := by
  obtain ⟨_,ha,_⟩ := good_factors hp
  have ht : x*(x-a)*(x-b) ≠ 0 := he ▸ pow_ne_zero 2 hy
  have ha₀ : a ≠ 0 := fun hz => ha (hz ▸ p.asIdeal.zero_mem)
  change Even (ord p (a*x))
  rw [ord_mul p (mul_ne_zero ha₀ (left_ne_zero_of_mul (left_ne_zero_of_mul ht))),
    ord_zero ha,zero_add]
  exact (cubic_parity x a b y hy he p hp).1

theorem second_radical_even (x a b y t : A) (hy : y ≠ 0) (he : y^2 = x*(x-a)*(x-b))
    (ht : t^2 = a*x)
    (p : HeightOneSpectrum A) (hp : ¬Ideal.span {2*a*b*(a-b)} ≤ p.asIdeal) :
    Even (multiplicity p.asIdeal (Ideal.span {t-a})) := by
  obtain ⟨h₂,ha,_⟩ := good_factors hp
  have hn : x*(x-a)*(x-b) ≠ 0 := he ▸ pow_ne_zero 2 hy
  have ha₀ : a ≠ 0 := fun hz => ha (hz ▸ p.asIdeal.zero_mem)
  have hx : x-a ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hs : (t-a)*(t+a) = a*(x-a) := by linear_combination ht
  have hs' : (t-a)*(t+a) ≠ 0 := hs ▸ mul_ne_zero ha₀ hx
  change Even (ord p (t-a))
  by_cases hm : t-a ∈ p.asIdeal
  · have hh : t+a ∉ p.asIdeal := by
      intro h
      have h' : 2*a ∈ p.asIdeal := by
        rw [show 2*a = (t+a)-(t-a) by ring]
        exact p.asIdeal.sub_mem h hm
      exact ha ((p.isPrime.mul_mem_iff_mem_or_mem.mp h').resolve_left h₂)
    have h := congrArg (ord p) hs
    rw [ord_mul p hs',ord_mul p (mul_ne_zero ha₀ hx),ord_zero hh,ord_zero ha,
      add_zero,zero_add] at h
    rw [h]
    exact (cubic_parity x a b y hy he p hp).2
  · rw [ord_zero hm]; exact ⟨0,rfl⟩

theorem cubic_physical_cases (x a b y : A) (ha : a ≠ 0) (he : y^2 = x*(x-a)*(x-b)) :
    (y = 0 ∧ (x = 0 ∨ x = a ∨ x = b)) ∨
    (y ≠ 0 ∧ a*x ≠ 0 ∧ ∀ t : A, t^2 = a*x → t-a ≠ 0) := by
  by_cases hy : y = 0
  · exact Or.inl ⟨hy,by simpa [hy,mul_eq_zero,sub_eq_zero,or_assoc] using he.symm⟩
  right
  have hn : x*(x-a)*(x-b) ≠ 0 := he ▸ pow_ne_zero 2 hy
  have hx := left_ne_zero_of_mul hn
  refine ⟨hy,mul_ne_zero ha (left_ne_zero_of_mul hx),fun t ht hz => ?_⟩
  apply mul_ne_zero ha (right_ne_zero_of_mul hx)
  rw [show a*(x-a) = (t-a)*(t+a) by linear_combination -ht,hz,zero_mul]

/-- Even when y=0 one can translate the roots so x=b. In that case
both radicands are units outside the bad-prime ideal. -/
theorem first_radical_even_away (x a b y : A) (hx : x*(x-a) ≠ 0)
    (he : y^2 = x*(x-a)*(x-b))
    (p : HeightOneSpectrum A) (hp : ¬Ideal.span {2*a*b*(a-b)} ≤ p.asIdeal) :
    Even (multiplicity p.asIdeal (Ideal.span {a*x})) := by
  by_cases hy : y = 0
  · have hx' : x = b :=
      sub_eq_zero.mp ((mul_eq_zero.mp (show x*(x-a)*(x-b) = 0 by rw [← he,hy]; simp)).resolve_left hx)
    obtain ⟨_,ha,hb,_⟩ := good_factors hp
    have h : a*x ∉ p.asIdeal := by rw [hx',p.isPrime.mul_mem_iff_mem_or_mem]; exact not_or.mpr ⟨ha,hb⟩
    change Even (ord p (a*x))
    rw [ord_zero h]
    exact ⟨0,rfl⟩
  exact first_radical_even x a b y hy he p hp

theorem second_radical_even_away (x a b y t : A) (hx : x*(x-a) ≠ 0)
    (he : y^2 = x*(x-a)*(x-b)) (ht : t^2 = a*x)
    (p : HeightOneSpectrum A) (hp : ¬Ideal.span {2*a*b*(a-b)} ≤ p.asIdeal) :
    Even (multiplicity p.asIdeal (Ideal.span {t-a})) := by
  by_cases hy : y = 0
  · have hx' : x = b :=
      sub_eq_zero.mp ((mul_eq_zero.mp (show x*(x-a)*(x-b) = 0 by rw [← he,hy]; simp)).resolve_left hx)
    obtain ⟨_,ha,_,hab⟩ := good_factors hp
    have hs : (t-a)*(t+a) = a*(x-a) := by linear_combination ht
    have h : t-a ∉ p.asIdeal := by
      intro hm
      have hn := p.asIdeal.mul_mem_right (t+a) hm
      rw [hs,hx'] at hn
      have hba := (p.isPrime.mul_mem_iff_mem_or_mem.mp hn).resolve_left ha
      exact hab (by simpa using p.asIdeal.neg_mem hba)
    change Even (ord p (t-a))
    rw [ord_zero h]
    exact ⟨0,rfl⟩
  exact second_radical_even x a b y t hy he ht p hp

#print axioms cubic_physical_cases
#print axioms first_radical_even_away
#print axioms second_radical_even_away
end
end Buchi.S4
