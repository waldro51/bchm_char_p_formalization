module

public import BCHM.Session4.ConeGlue
public import BCHM.Session4.PullLine

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Line
variable {X Y Z : Scheme.{u}} (L : Line X) (g : Y ⟶ X)
namespace Cone

/-- The map over a morphism on the base preserves the affine parameter. -/
def mapChart (i : L.I) : Piece (L.pull g) i ⟶ Piece L i :=
  AffineSpace.map PUnit.{u+1} (g ∣_ L.V i)

@[reassoc]
theorem mapChart_proj (i : L.I) :
    mapChart L g i ≫ proj L i = proj (L.pull g) i ≫ g := by
  unfold mapChart proj base
  erw [← Category.assoc,AffineSpace.map_over,Category.assoc,morphismRestrict_ι,
    Category.assoc]
  rfl

theorem mapChart_coord (i : L.I) : (mapChart L g i).appTop (coord L i) = coord (L.pull g) i :=
  AffineSpace.map_appTop_coord _ _

theorem factor_pull (i j : L.I) (f : Z ⟶ Y)
    (hi : ∀ z, f z ∈ (L.pull g).V i) (hj : ∀ z, f z ∈ (L.pull g).V j) :
    factor (L.pull g) i j f hi hj =
      factor L i j (f ≫ g) (fun z => hi z) (fun z => hj z) := by
  have h : (⊤ : Z.Opens) ≤ (f ≫ g) ⁻¹ᵁ (L.V i ⊓ L.V j) := fun z _ => ⟨hi z,hj z⟩
  exact (congrArg (fun φ : Γ(X,L.V i ⊓ L.V j) ⟶ Γ(Z,⊤) => φ (L.u i j).val)
    (Scheme.Hom.comp_appLE f g _ _ h)).symm

theorem move_mapChart {i j : L.I} {a : Z ⟶ Piece (L.pull g) i}
    {b : Z ⟶ Piece (L.pull g) j} (h : Move a b) :
    Move (a ≫ mapChart L g i) (b ≫ mapChart L g j) := by
  have ha : (a ≫ mapChart L g i) ≫ proj L i = (a ≫ proj (L.pull g) i) ≫ g := by
    rw [Category.assoc,mapChart_proj,← Category.assoc]
  have e : (a ≫ mapChart L g i) ≫ proj L i = (b ≫ mapChart L g j) ≫ proj L j := by
    rw [ha,h.base_eq]
    symm
    rw [Category.assoc b (mapChart L g j),mapChart_proj,← Category.assoc]
  refine ⟨e,?_⟩
  rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,
    CommRingCat.comp_apply,mapChart_coord,mapChart_coord,h.scale,factor_pull]
  congr 1
  exact factor_congr ha.symm

theorem Move.chart_eq {i j : L.I} {a : Z ⟶ Piece L i} {b : Z ⟶ Piece L j}
    (h : Move a b) : a ≫ L.chart i = b ≫ L.chart j := by
  have ht : Set.range a ⊆ Set.range (overlap L i j).ι := by
    rw [(overlap L i j).range_ι]
    rintro _ ⟨z,rfl⟩
    exact inChart (L:=L) h.base_eq (inside L b) z
  let v := IsOpenImmersion.lift (overlap L i j).ι a ht
  have hv : v ≫ (overlap L i j).ι = a := IsOpenImmersion.lift_fac _ _ _
  have ha := (changeChart_spec L i j).precomp v
  rw [hv] at ha
  have hb := ha.unique h
  have he : changeChart L i j ≫ (overlap L j i).ι ≫ L.chart j = (overlap L i j).ι ≫ L.chart i :=
    (data L).t_ι i j
  rw [← hb,← hv]
  simp only [Category.assoc,he]

end Cone

def mapTotal : (L.pull g).total ⟶ L.total :=
  Multicoequalizer.desc (Cone.data (L.pull g)).toGlueData.diagram _
    (fun i => Cone.mapChart L g i ≫ L.chart i) <| by
      rintro ⟨i,j⟩
      change (Cone.overlap (L.pull g) i j).ι ≫ Cone.mapChart L g i ≫ L.chart i =
        Cone.changeChart (L.pull g) i j ≫ (Cone.overlap (L.pull g) j i).ι ≫
          Cone.mapChart L g j ≫ L.chart j
      simpa only [Category.assoc] using
        Cone.Move.chart_eq L (Cone.move_mapChart L g (Cone.changeChart_spec (L.pull g) i j))

@[reassoc]
theorem chart_mapTotal (i : L.I) :
    (L.pull g).chart i ≫ L.mapTotal g = Cone.mapChart L g i ≫ L.chart i :=
  Multicoequalizer.π_desc _ _ _ _ _

theorem mapTotalPullback : IsPullback (L.mapTotal g) (L.pull g).proj L.proj g := by
  let M := L.pull g
  let 𝒰 := Y.openCoverOfIsOpenCover M.V M.cover
  apply IsPullback.flip
  refine Scheme.isPullback_of_openCover _ _ _ _ 𝒰 (fun i => ?_)
  change IsPullback (pullback.snd M.proj (M.V i).ι)
    (pullback.fst M.proj (M.V i).ι ≫ L.mapTotal g) ((M.V i).ι ≫ g) L.proj
  have h : IsPullback (Cone.base M i) (M.chart i ≫ L.mapTotal g)
      ((M.V i).ι ≫ g) L.proj := by
    have hs := (AffineSpace.isPullback_map (n:=PUnit.{u+1}) (g ∣_ L.V i)).flip.paste_vert
      (L.chartPullback i)
    rw [morphismRestrict_ι] at hs
    unfold M
    erw [chart_mapTotal]
    exact hs
  let e := (M.chartPullback i).flip.isoPullback
  refine IsPullback.of_iso h e (.refl _) (.refl _) (.refl _) ?_ ?_ (by simp) (by simp)
  · simp [e]
  simp [e]

end BCHM.BPF.Line
end
