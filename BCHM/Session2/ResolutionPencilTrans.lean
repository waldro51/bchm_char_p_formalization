module

public import BCHM.Session2.ResolutionPencilFibre
import BCHM.Session3.GStepsSupport
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-! The pencil function itself is a transcendence parameter up
to a finite extension. No separability is needed. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.Divisors
open scoped Classical
universe u
namespace BCHM.Comparison.PencilBlowup

open FanBlowup
variable {k : Type u} [Field k] {X Y W Z : Variety k}
    {a : Modification Y X} {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}


theorem Blown.transcendental (h : Blown J a) {E : Prime Y} (e : a.f E.val = C.x) :
    ∃ u : Y.S.presheaf.stalk E.val, algebraMap _ Y.S.functionField u = a.pull J.μ ∧
      (letI := (ResidueField.map (centreMap a e)).toAlgebra
       Transcendental (ResidueField (X.S.presheaf.stalk C.x)) (residue _ u)) := by
  obtain ⟨I,hI⟩ := supported D.dlt.1.2.1.1 D.S J.m
  obtain ⟨K,hK⟩ := supported D.dlt.1.2.1.1 D.A J.l
  obtain ⟨s,t,hs,ht,he,hμ⟩ := pencil_presents J hI hK C.x
  have hl {x : X.S} (hx : a.f E.val = x) :
      FanBlowup.Initial (centreMap a hx) (IdealSheafData.stalk (I ⊔ K) x) := by
    subst x
    obtain ⟨p,hp,_⟩ := valueInRing D.dlt.1.2.1.1 J.cartier.1 (a.f E.val)
    obtain ⟨q,hq,_⟩ := valueInRing D.dlt.1.2.1.1 J.cartier.2 (a.f E.val)
    rw [sum_stalk (hI.stalk hp) (hK.stalk hq)]
    exact h.charts E.val p q hp hq
  have hi := hl e
  rw [he,Set.pair_comm] at hi
  have := h.graph.1.stalk_normal E.val
  have hs' := (map_ne_zero_iff _ (centreMap.inj e)).mpr hs
  have ht' := (map_ne_zero_iff _ (centreMap.inj e)).mpr ht
  have hd := centreMap.degree e C.codim
  obtain ⟨u,hu⟩ := (both hi ht' hs' hd).1
  refine ⟨u,?_,hi.transcendental ht' hu hd⟩
  rw [← hμ,map_div₀,← centreMap.comm e s,← centreMap.comm e t,hu,map_mul,
    mul_div_cancel_left₀ _ (Scheme.algebraMap_functionField_ne_zero ht')]

end BCHM.Comparison.PencilBlowup
end
end

