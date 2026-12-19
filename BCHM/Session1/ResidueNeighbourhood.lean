module

public import BCHM.Session1.ResidueLift
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeContinuous
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-! A vertical test curve over a closed point lifts to the base change
of a neighbourhood of that point on the small étale site. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
universe u
namespace BCHM.Session1.Lattice

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {π : X.S ⟶ U.S} (hπ : ProjectiveOver π) {C : Curve X}

include hπ in
theorem lift_neighbourhood {y : U.S} (hy : IsClosed ({y} : Set U.S))
    (h : ∀ t, π (C.f t) = y) {V : U.S.Etale} (hv : y ∈ Set.range V.hom) :
    Nonempty (Scheme.Etale.mk (𝟙 C.T.S) ⟶ (smallEtaleBaseChange C.f).obj
       ((smallEtaleBaseChange π).obj V)) := by
  have : Etale V.hom := V.prop
  obtain ⟨g,hg⟩ := lift_vertical hπ hy h V.hom hv
  let i := smallEtaleBaseChangeObjIso π V
  have fac : g ≫ i.inv ≫ ((smallEtaleBaseChange π).obj V).hom = C.f := by
    rw [← smallEtaleBaseChangeObjIso_hom_fst, i.inv_hom_id_assoc,hg]
  refine ⟨MorphismProperty.Over.homMk
    (pullback.lift (g ≫ i.inv) (𝟙 C.T.S)
      ((Category.assoc _ _ _).trans (fac.trans (Category.id_comp C.f).symm)))
    (pullback.lift_snd _ _ _) trivial⟩

theorem neighbourhood_range {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) {y : S} (h : s default = y)
    {V : S.Etale} (v : (Scheme.pointSmallEtale s).fiber.obj V) : y ∈ Set.range V.hom := by
  obtain ⟨z,hz⟩ := Scheme.pointSmallEtaleFiberObjToPreimage s h v
  exact ⟨z,hz⟩

end BCHM.Session1.Lattice
end