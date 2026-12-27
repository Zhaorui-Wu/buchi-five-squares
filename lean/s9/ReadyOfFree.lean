import PresentRows
import SecondChart

open Polynomial
namespace Buchi.S9
noncomputable section
variable {k E : Type} [Field k] [Field E] [Algebra k E] (p : ℕ) [Fact p.Prime]
local notation "R₉" => BuchiS8.R
local notation "P₉" => p ^ 21

theorem prime_from_kernel {c : k[X][X]} (hc : Prime c) (x v : E)
    (hker : ∀ f : k[X][X], eval₂RingHom (aeval x).toRingHom v f = 0 ↔
      curveStar P₉ c ∣ f) : Prime (curveStar P₉ c) := by
  have nz : curveStar P₉ c ≠ 0 :=
    (map_ne_zero_iff (mapRingHom (expand k P₉).toRingHom)
      (Polynomial.map_injective _ (expand_injective (pow_pos (Fact.out : p.Prime).pos 21)))).mpr
        hc.ne_zero
  refine ⟨nz,?_,?_⟩
  · intro hu
    have he := (hker 1).mpr (isUnit_iff_dvd_one.mp hu)
    exact one_ne_zero ((map_one _).symm.trans he)
  · intro a b hab
    rwa [← hker, map_mul, mul_eq_zero, hker, hker] at hab

def FreeCoefficients (k : Type) [Field k] (p : ℕ) : Prop :=
  ∀ (D I : Type) [Field D] [Algebra k D],
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : Infinite K) (_ : CharP K p)
      (_ : PerfectRing K p) (L : Type) (_ : Field L) (_ : Algebra D L)
      (_ : Algebra k L) (_ : Infinite L) (_ : IsScalarTower k D L)
      (ι : K →ₐ[k] L) (N : I → K), AlgebraicIndependent D (fun i => ι (N i)) ∧
      ∀ {B : Type} (b : B → K), LinearIndependent k b → LinearIndependent D (fun i => ι (b i))

theorem ready_of_free (free : FreeCoefficients k p) (c : k[X][X])
    (hc : Prime c) (dc : ∀ i ∈ c.support, (c.coeff i).natDegree + i ≤ R₉) :
    SecondReady p c := by
  intro G dg E _ _ _ x v hker _ J _ jets
  obtain ⟨a⟩ := jets.prepare (prime_from_kernel p hc x v hker) dc dg
  let D := RatFunc E
  let t : D := RatFunc.X
  have htt : Transcendental E t := RatFunc.transcendental_X
  obtain ⟨K,_,_,_,_,_,L,_,_,_,_,_,ι,N,hN,hlin⟩ := free D (Option (Fin 21) × J)
  have ch := second_chart p x v t ι hker htt a.hH a.hd a.hF a.hz hlin
  have h : OnChart p x v t ι (secondChartMap p x v t ι) :=
    ⟨secondChartMap_C p x v t ι,secondChartMap_z ..,secondChartMap_v ..,secondChartMap_x ..,
      secondChartMap_slot p x v t ι⟩
  exact h.present htt.ne_zero a N hN ch

#print axioms ready_of_free
end
end Buchi.S9
