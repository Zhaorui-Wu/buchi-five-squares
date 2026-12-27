import FactorList
import ProjectAll
import SignFromProjection
import SwapPlane
import SignCaps
open Polynomial Buchi.S9 BuchiS8
namespace Buchi.S11
variable {k S L E : Type} [Field k] [CommRing S] [Algebra k S] [Field L] [Field E]

theorem project_sign (ι : k[X][X] →+* S) (σ : S →+* S[X]) (b : S →+* L)
    (a : k[X][X] →+* E) (s : Set S) (P : ℕ)
    (hd : ∀ (F : k[X][X]) (d : ℕ), (∀ j ∈ F.support, (F.coeff j).natDegree+j ≤ d) →
      (σ (ι F)).natDegree ≤ d*P)
    (ev : ∀ G, a G ≠ 0 → b (ι G) ≠ 0)
    (B : k[X][X]) (hb : B ≠ 0) (db : ∀ j ∈ B.support, (B.coeff j).natDegree+j < R)
    (hs : ι B ∈ scaledSpan σ s (R*P))
    (loc : ∀ G, (∀ V ∈ family ι σ b s R N₀ halfK P, G ∣ V) → a G ≠ 0)
    (w : S → ℝ) (hι : ∀ c : k, ι (C (C c)) = algebraMap k S c)
    (hσ : ∀ c : k, (σ (algebraMap k S c)).natDegree ≤ 0)
    (hw : CostBound k w) (hc : ∀ (n : ℕ) (z : S), (σ z).natDegree ≤ n*P → w z ≤ 4*(M₁:ℝ)*n)
    (bx : b (ι (C X)) ≠ 0) (by' : b (ι X) ≠ 0)
    (dx : (σ (ι (C X))).natDegree ≤ P) (dy : (σ (ι X)).natDegree ≤ P)
    (hv : ∀ x ∈ s, b x = 0)
    (wx : 1 ≤ w (ι (C X))) :
    ∃ z ∈ last σ s (ι (C X)) (ι X) lastK primeK P w, b z ≠ 0 := by
  obtain ⟨A,U,ha,da,bu,du,h⟩ := project_all ι σ b a s P hd ev B hb db hs loc
  exact sign_from_projection σ b s ι P A U w hι hσ ha da bu du h wx hw hc bx by' dx dy hv

theorem either_axis (ι : k[X][X] →+* S) (σ : S →+* S[X]) (b : S →+* L)
    (a : k[X][X] →+* E) (s : Set S) (P : ℕ)
    (hd : ∀ (F : k[X][X]) (d : ℕ), (∀ j ∈ F.support, (F.coeff j).natDegree+j ≤ d) →
      (σ (ι F)).natDegree ≤ d*P)
    (ev : ∀ G, a G ≠ 0 → b (ι G) ≠ 0)
    (B : k[X][X]) (hb : B ≠ 0) (db : ∀ j ∈ B.support, (B.coeff j).natDegree+j < R)
    (hs : ι B ∈ scaledSpan σ s (R*P))
    (loc : ∀ G, (∀ V ∈ family ι σ b s R N₀ halfK P, G ∣ V) → a G ≠ 0)
    (w : S → ℝ) (hι : ∀ c : k, ι (C (C c)) = algebraMap k S c)
    (hσ : ∀ c : k, (σ (algebraMap k S c)).natDegree ≤ 0)
    (hw : CostBound k w) (hc : ∀ (n : ℕ) (z : S), (σ z).natDegree ≤ n*P → w z ≤ 4*(M₁:ℝ)*n)
    (bx : b (ι (C X)) ≠ 0) (by' : b (ι X) ≠ 0)
    (dx : (σ (ι (C X))).natDegree ≤ P) (dy : (σ (ι X)).natDegree ≤ P)
    (hv : ∀ x ∈ s, b x = 0)
    (axis : 1 ≤ w (ι (C X)) ∨ 1 ≤ w (ι X)) :
    ∃ z ∈ last σ s (ι (C X)) (ι X) lastK primeK P w, b z ≠ 0 := by
  rcases axis with h|h
  · exact project_sign ι σ b a s P hd ev B hb db hs loc w hι hσ hw hc bx by' dx dy hv h
  let τ := (swapPlane k).toRingHom
  let ι' := ι.comp τ
  have e (V) : ι' (swapPlane k V) = ι V := by
    change ι (swapPlane k (swapPlane k V)) = _
    rw [swapPlane_swapPlane]
  have loc' : ∀ G, (∀ V ∈ family ι' σ b s R N₀ halfK P, G ∣ V) → a (τ G) ≠ 0 := by
    intro G hg
    apply loc
    rintro V ⟨hn,dV,z,hz,dz,h⟩
    have hm : swapPlane k V ∈ family ι' σ b s R N₀ halfK P :=
      ⟨(map_ne_zero_iff _ (swapPlane k).injective).mpr hn,swap_degree _ _ dV,z,hz,dz,by rw [e]; exact h⟩
    have dv := map_dvd (swapPlane k) (hg _ hm)
    rw [swapPlane_swapPlane] at dv
    exact dv
  have ex : ι' (C X) = ι X := by change ι (swapPlane k (C X)) = _; rw [swapPlane_C_X]
  have ey : ι' X = ι (C X) := by change ι (swapPlane k X) = _; rw [swapPlane_X]
  have he := project_sign ι' σ b (a.comp τ) s P
    (fun F d df => hd _ d (swap_degree F d df)) (fun G => ev (τ G))
    (swapPlane k B) ((map_ne_zero_iff _ (swapPlane k).injective).mpr hb)
    (swap_degree_lt B R db) (by rw [e]; exact hs) loc' w
    (fun c => by change ι (swapPlane k (C (C c))) = _; rw [swapPlane_C_C,hι])
    hσ hw hc (by rw [ex]; exact by') (by rw [ey]; exact bx)
    (by rw [ex]; exact dy) (by rw [ey]; exact dx) hv (by rw [ex]; exact h)
  rw [ex,ey] at he
  simpa only [last, mul_comm (ι X) (ι (C X)), add_comm (w (ι X)) (w (ι (C X)))] using he

#print axioms either_axis
end Buchi.S11
