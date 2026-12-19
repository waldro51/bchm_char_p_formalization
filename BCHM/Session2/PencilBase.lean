module
public import BCHM.Session2.CutPoint
import BCHM.Session5.MovActions
import BCHM.Divisors

/-! Compatibility of the residue map on the cut with the morphism to
the base. The two maps agree after evaluation on the old crossing. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExpansion
open Cuts
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C}

theorem residueBase (hc : Retained C) (hg : G.Valid)
    (w : W.S.presheaf.stalk (D.f.f C.x)) :
    G.reduces (D.f.pull (value W _ w)) (atMap G.π _ hg.1 w) := by
  let t := D.f.f.stalkMap C.x w
  have ht : value X C.x t = D.f.pull (value W _ w) := D.f.pull_stalk _ w
  obtain ⟨R,_,_,_,⟨E,ν,hπ,_,_,_,_,_,ha⟩,_⟩ := hg.2.2.2.2.2.2
  have he : R.π E.val = D.f.f C.x := by
    rw [← ν.generic,← Scheme.Hom.comp_apply,hπ,hg.1]
  obtain ⟨s,hs,hb⟩ := Cuts.evaluate R hc he ν t
  have hw : back hc t = w := (RingEquiv.ofBijective _ (baseIso hc)).symm_apply_apply w
  rw [hw,atMap_congr hπ _ ((congrArg R.π ν.generic).trans he) hg.1] at hb
  obtain ⟨s',hs',hb'⟩ := ha (value X C.x t) (G.res t) ⟨t,rfl,rfl⟩
  rw [restrictUnique hs' hs] at hb'
  exact ⟨t,ht,restrictUnique hb' hb⟩

theorem equalFromStalk {f g : X.S ⟶ W.S} {x : W.S}
    (hf : f (genericPoint X.S) = x) (hg : g (genericPoint X.S) = x)
    (h : ∀ w, atMap f _ hf w = atMap g _ hg w) : f = g := by
  apply NV.sameGeneric
  have aux {x : W.S} (j : X.S ⟶ W.S) (hj : j (genericPoint X.S) = x) :
      X.S.fromSpecStalk (genericPoint X.S) ≫ j =
        Spec.map (CommRingCat.ofHom (atMap j _ hj)) ≫ W.S.fromSpecStalk x := by
    subst x
    exact (Scheme.SpecMap_stalkMap_fromSpecStalk j).symm
  rw [aux f hf,aux g hg,show atMap f _ hf = atMap g _ hg from RingHom.ext h]

end BCHM.Comparison.PencilExpansion
end
