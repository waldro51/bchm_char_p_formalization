module

public import BCHM.Types.NefReduction
public import BCHM.Session5.Avoid
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Over the good open the inverse image of an irreducible closed subset
is irreducible. Only the fibres at closed points are tested. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Parameters
variable {k : Type u} [Field k] {X Y : Variety k}

theorem openImage (f : X.S ⟶ Y.S) (hf : ProjectiveOver f) (V : Y.S.Opens)
    (hflat : Flat (f ∣_ V)) {A : Set X.S} (ha : IsOpen A) :
    IsOpen ((V : Set Y.S) ∩ (f '' A)) := by
  have := isProper_of_isProjectiveMorphism _ hf.1
  have : LocallyOfFinitePresentation f := inferInstance
  let O := f ⁻¹ᵁ V
  have he : V.ι '' ((f ∣_ V) '' (O.ι ⁻¹' A)) = (V : Set Y.S) ∩ (f '' A) := by
    ext y
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨((f ∣_ V) x).property,x.val,hx,(morphismRestrict_base_coe f V x).symm⟩
    · rintro ⟨hy,x,hx,rfl⟩
      let z : O := ⟨x,hy⟩
      exact ⟨_,⟨z,hx,rfl⟩,morphismRestrict_base_coe f V z⟩
  rw [← he]
  exact V.ι.isOpenEmbedding.isOpenMap _ ((f ∣_ V).isOpenMap _ (ha.preimage O.ι.continuous))

theorem irreducible (G : Graph X) {L : Divisor X} {V : G.Y.S.Opens} (hg : G.Good L V)
    {Z : Set G.Y.S} (hc : IsClosed Z) (hi : IsIrreducible Z) {w : G.Γ.S}
    (hw : G.q w ∈ Z) (hv : G.q w ∈ V) :
    IsIrreducible (G.q ⁻¹' (Z ∩ (V : Set G.Y.S))) := by
  have := varietyFiniteType G.Y
  have := LocallyOfFiniteType.jacobsonSpace G.Y.toSpec
  refine ⟨⟨w,hw,hv⟩,?_⟩
  rintro A B ha hb ⟨x,⟨hx,hx'⟩,hxa⟩ ⟨y,⟨hy,hy'⟩,hyb⟩
  have hA := openImage G.q G.proj V hg.2.1 ha
  have hB := openImage G.q G.proj V hg.2.1 hb
  have h := hi.2 _ _ hA hB ⟨_,hx,hx',x,hxa,rfl⟩ ⟨_,hy,hy',y,hyb,rfl⟩
  obtain ⟨z,⟨hz,⟨hz',u,hu,hu'⟩,_,v,hv,hv'⟩,hcl⟩ :=
    nonempty_inter_closedPoints h (hc.isLocallyClosed.inter (hA.inter hB).isLocallyClosed)
  obtain ⟨a,ha',hab⟩ := (hg.2.2 z hz' hcl).1.2 _ _ ha hb ⟨u,hu',hu⟩ ⟨v,hv',hv⟩
  change G.q a = z at ha'
  exact ⟨a,show G.q a ∈ Z ∩ (V : Set G.Y.S) by rw [ha']; exact ⟨hz,hz'⟩,hab⟩

end BCHM.NR.Parameters
end
