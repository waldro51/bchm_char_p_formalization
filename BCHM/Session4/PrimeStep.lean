module

public import BCHM.Session4.PrimeStepCore
public import BCHM.Steps
import BCHM.Session4.ExDimension

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM
variable {k : Type u} [Field k] {X U : Variety k}
  {K B : Divisor X} {π : X.S ⟶ U.S} {α : CurveClass X}
  [IsAlgClosed k] {p n : ℕ} [CharP k p] [ind : InductionBound.{u} p]

/-- At dimension zero there are no prime divisors, even on a
modification. The identity is already a factorial dlt model. -/
theorem dltModificationInScope (hp : p.Prime) (hr : InScope p X)
    (K B : Divisor X) (h : SubPair K B) (hb : IsBoundary B)
    (hrat : RationalDiv B) (_hq : QCartier (K+B)) (hf : QFactorial X ∨ LC K B) :
    ∃ (Y : Variety k) (a : Modification Y X) (L G F : Divisor Y),
      QFactorial Y ∧ Dlt L G ∧ PushesTo a L K ∧ PushesTo a G B ∧
      (∀ E, Exceptional a E → G E = 1) ∧ PullsTo a (K+B) (L+G+F) ∧
      0 ≤ F ∧ a.f '' support F ⊆ NonLocus K B ∧ (LC K B → F = 0) := by
  obtain ⟨d,hd,_⟩ := h.2.1
  by_cases hpos : 0 < d
  · have hle := hr.dim_le hd
    exact Session4.dltModificationOfThrough hp hr.inRange hd (ind.lower d hpos hle)
      (ind.prime k d hle) h hb hrat hf
  have hnone (E : Prime X) : False := hpos (Session4.posDimOfPrime hd E)
  have hmod {T : Variety k} (a : Modification T X) (E : Prime T) : False :=
    hpos (Session4.posDimOfPrime ((Session4.dimensionOfModification a).trans hd) E)
  have hfac : QFactorial X := by
    intro D _
    exact ⟨1,one_pos,fun _ => ⟨⊤,1,trivial,one_ne_zero,fun E => (hnone E).elim⟩⟩
  have hDlt : Dlt K B :=
    ⟨⟨hb.1,h,fun _ _ a E => (hmod a E).elim⟩,⊥,fun _ hx => hx.elim,
      fun _ _ a E => (hmod a E).elim⟩
  exact ⟨X,Modification.identity X,K,B,0,hfac,hDlt,fun P => (hnone P).elim,
    fun P => (hnone P).elim,fun E => (hnone E).elim,fun E => (hnone E).elim,
    le_rfl,by simp [support],fun _ => rfl⟩

namespace Session4

theorem lengthModification (hp : p.Prime) (hle : n ≤ ind.maxDim) :
    LengthModification k p n :=
  fun _ hd => dltModificationInScope hp (InScope.of_dim hd hle)

/-- Adjunction for the prime step calls the lower-dimensional program. -/
theorem primeStep (hp : p.Prime) (hr : InScope p X)
    (hπ : ProjectiveOver π) (hd : topologicalKrullDim X.S = n) (h : LC K B)
    (hq : QFactorial X) (hb : RationalDiv B) (hα : Extremal π α) (hn : α (K+B) < 0)
    (P : Prime X) (hs : α P.divisor < 0) : RationalGenerator π (K+B) (n-1) α := by
  have hle := hr.dim_le hd
  have ih := ind.lower n (posDimOfPrime hd P) hle
  refine primeStepWith hp hr.inRange (lengthModification hp hle) ?_ hπ hd h hq hb hα hn P hs
  intro T v m hm _ hv hd' A D hlc γ hγ hneg
  exact ((ih k m (by omega)).rays v hv hd' A D hlc γ hγ hneg).1

end Session4
end BCHM
end
end
