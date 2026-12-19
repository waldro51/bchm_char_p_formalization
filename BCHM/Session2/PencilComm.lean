module
public import BCHM.Session2.PencilFramePoint
public import BCHM.Session2.PencilBase
import BCHM.Session2.PencilSmallResidue
import BCHM.Session2.ResolutionProduct
import BCHM.Divisors
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The two composites over the base agree on its local functions.
Projectivity then follows from projectivity of the bundle and the cut. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExpansion.Frame
open Cuts PencilExtension
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}
  {T : Frame B G} {π : T.R.T.S ⟶ B.V.S}

theorem mark (he : extendsPoint T.point T.eval π) {f : B.V.F} {s : T.U.F}
    (hr : Reg T.point f) (hs : RestrictsFunction T.ν.ι (B.f.pull f) s) :
    RestrictsFunction π f (T.field s) := by
  obtain ⟨a,rfl⟩ := hr
  rw [restrictUnique hs (T.evaluate a),RingEquiv.apply_symm_apply]
  exact PencilExtension.restrict he a

theorem overBase (hc : Retained C) (hg : G.Valid) (he : extendsPoint T.point T.eval π) :
    π ≫ B.s.f = T.R.π ≫ G.π := by
  have hv : B.s.f T.point = D.f.f C.x := by rw [T.point_eq,PencilNumerical.basePoint]
  have hπ := centre he
  refine equalFromStalk (x := D.f.f C.x) (by rw [Scheme.Hom.comp_apply,hπ,hv])
    (by rw [Scheme.Hom.comp_apply,T.R.dominant,hg.1]) fun w => ?_
  rw [atMap_comp B.s.f π _ hπ hv,atMap_comp G.π T.R.π _ T.R.dominant hg.1,
    RingHom.comp_apply,RingHom.comp_apply]
  let f := value W _ w
  let g := atMap G.π _ hg.1 w
  have hr := pull_at B.s _ hv w
  have hs : RestrictsFunction π (B.s.pull f) (T.R.ι g) := by
    obtain ⟨t,ht,hg'⟩ := T.coefficients _ _ (residueBase hc hg w)
    rw [← hg']
    refine mark he ⟨_,hr.symm⟩ ?_
    rw [Modification.pull_comp B.s B.f (Resolution.compose D.f B.r) B.comm,
      ← Modification.pull_comp D.f B.r _ rfl]
    exact ht
  have h₁ := restrict_at_generic π hπ (atMap B.s.f _ hv w)
  rw [← hr] at h₁
  have h₂ := restrict_at_generic T.R.π T.R.dominant g
  have hη : value G.G (genericPoint G.G.S) g = g := by
    change G.G.S.presheaf.stalkSpecializes (specializes_refl (genericPoint G.G.S)) g = g
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  rw [hη] at h₂
  exact (restrictUnique h₁ hs).trans (restrictUnique (T.R.pull g) h₂)

theorem projective (h : π ≫ B.s.f = T.R.π ≫ G.π) : ProjectiveOver π := by
  have := isProper_of_isProjectiveMorphism _ B.s.projective.1
  refine ⟨IsProjectiveMorphism.of_comp π B.s.f (by
    rw [h]
    exact IsProjectiveMorphism.comp T.R.projective.1 G.projective.1),?_⟩
  rw [← B.s.projective.2,← Category.assoc,h,Category.assoc,G.projective.2,T.R.projective.2]

end BCHM.Comparison.PencilExpansion.Frame
end
