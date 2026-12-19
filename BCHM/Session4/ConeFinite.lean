module

public import BCHM.Session4.ConeEval
public import BCHM.Session4.ConePolynomial

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Line
variable {X Y B : Scheme.{u}} {m : ℕ} {ι : Type u} (L : Line X)
variable (s : ι → PatchSection L (𝟙 X) m)

/-- The affine-space morphism given by simultaneous evaluation over X. -/
def evalFamily : L.total ⟶ 𝔸(ι; X) :=
  AffineSpace.homOfVector L.proj (fun j => L.eval (s j))

@[reassoc (attr := simp)]
theorem evalFamily_proj : L.evalFamily s ≫ 𝔸(ι; X) ↘ X = L.proj :=
  AffineSpace.homOfVector_over _ _

@[simp] theorem evalFamily_coord (j : ι) :
    (L.evalFamily s).appTop (AffineSpace.coord X j) = L.eval (s j) :=
  AffineSpace.homOfVector_appTop_coord _ _ _

namespace Cone
variable {L s}

theorem isUnit_localCoeff (t : PatchSection L (𝟙 X) m) (i : L.I)
    (f : Y ⟶ X) (h : ∀ y, f y ∈ X.basicOpen (t.coeff i)) :
    IsUnit (localCoeff L t i f (fun y => (X.basicOpen_le _ (h y)).2)) := by
  apply Y.toRingedSpace.isUnit_of_isUnit_germ
  intro y _
  erw [germ_localCoeff]
  exact ((X.mem_basicOpen (t.coeff i) _ (X.basicOpen_le _ (h y))).mp (h y)).map (f.stalkMap y).hom

def fromChart {i : L.I} {W : X.Opens} (h : W ≤ L.V i) : Plane W.toScheme ⟶ L.total :=
  AffineSpace.map PUnit.{u+1} (X.homOfLE h) ≫ L.chart i

theorem fromChart_square {i : L.I} {W : X.Opens} (h : W ≤ L.V i) :
    IsPullback (fromChart (L:=L) h) (forget W.toScheme) L.proj W.ι := by
  have hsq := (AffineSpace.isPullback_map (n:=PUnit.{u+1}) (X.homOfLE h)).paste_horiz
    (L.chartPullback i).flip
  rw [Scheme.homOfLE_ι] at hsq
  exact hsq

theorem eval_fromChart (t : PatchSection L (𝟙 X) m) {i : L.I} {W : X.Opens} (h : W ≤ L.V i) :
    (fromChart (L:=L) h).appTop (L.eval t) =
      (forget W.toScheme).appTop (localCoeff L t i W.ι (fun y => h y.property)) *
        variableT W.toScheme ^ m := by
  let a := AffineSpace.map PUnit.{u+1} (X.homOfLE h)
  change a.appTop ((L.chart i).appTop (L.eval t)) = _
  rw [chart_eval,polynomial_pull]
  have hv : a.appTop (coord L i) = variableT W.toScheme :=
    AffineSpace.map_appTop_coord _ _
  have he : a ≫ proj L i = forget W.toScheme ≫ W.ι := by
    unfold a proj base
    rw [← Category.assoc,AffineSpace.map_over,Category.assoc,Scheme.homOfLE_ι]
  erw [hv,localCoeff_comp]
  exact congrArg (fun z : Γ(Plane W.toScheme,⊤) => z * variableT W.toScheme ^ m)
    (localCoeff_congr L t he (hf:=inside L a) (hg:=fun y => h (forget W.toScheme y).property))

theorem evalSquare (s : ι → PatchSection L (𝟙 X) m) (f : Y ⟶ X)
    (a : Plane Y ⟶ L.total) (ha : IsPullback a (forget Y) L.proj f) :
    IsPullback a (AffineSpace.homOfVector (forget Y) (fun j => a.appTop (L.eval (s j))))
      (L.evalFamily s) (AffineSpace.map ι f) := by
  refine IsPullback.of_bot ?_ ?_ (AffineSpace.isPullback_map (n:=ι) f)
  · rw [AffineSpace.homOfVector_over,evalFamily_proj]
    exact ha
  · apply AffineSpace.hom_ext
    · rw [Category.assoc,Category.assoc,evalFamily_proj,AffineSpace.map_over,
        ← Category.assoc,AffineSpace.homOfVector_over]
      exact ha.w
    intro j
    rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,
      CommRingCat.comp_apply,evalFamily_coord,AffineSpace.map_appTop_coord,
      AffineSpace.homOfVector_appTop_coord]

theorem evalFiniteChart (s : ι → PatchSection L (𝟙 X) m)
    (hm : 0 < m) (j : ι) (i : L.I) (W : X.Opens) (hw : IsAffineOpen W)
    (hle : W ≤ X.basicOpen ((s j).coeff i)) :
    AlgebraicGeometry.IsFinite (pullback.snd (L.evalFamily s) (AffineSpace.map ι W.ι)) := by
  have : IsAffine W.toScheme := hw
  have hi : W ≤ L.V i := fun _ hx => (X.basicOpen_le _ (hle hx)).2
  let a := fromChart (L:=L) hi
  let v := fun j => a.appTop (L.eval (s j))
  let F := AffineSpace.homOfVector (forget W.toScheme) v
  have hs : AlgebraicGeometry.IsFinite F := by
    refine finiteMonomial F (AffineSpace.homOfVector_over _ _) j
      (isUnit_localCoeff (s j) i W.ι (fun y => hle y.property)) hm ?_
    unfold F
    rw [AffineSpace.homOfVector_appTop_coord]
    exact eval_fromChart _ hi
  have hpb := evalSquare s W.ι a (fromChart_square hi)
  rw [← hpb.isoPullback_inv_snd]
  exact MorphismProperty.comp_mem @AlgebraicGeometry.IsFinite _ _ inferInstance hs

end Cone

set_option backward.isDefEq.respectTransparency false in
/-- The relative affine evaluation map is finite on each trivialization
where one of the given sections generates. -/
theorem finiteEval (hm : 0 < m) (hs : ∀ x : X, ∃ j, (s j).NonzeroAt x) :
    AlgebraicGeometry.IsFinite (L.evalFamily s) := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P:=@AlgebraicGeometry.IsFinite)
  intro y
  let x := (𝔸(ι; X) ↘ X) y
  obtain ⟨j,i,hi,hu⟩ := hs x
  have hx : x ∈ X.basicOpen ((s j).coeff i) :=
    (X.mem_basicOpen ((s j).coeff i) x ⟨trivial,hi⟩).mpr hu
  obtain ⟨_,⟨W₀,hw,rfl⟩,hxW,hV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx (X.basicOpen ((s j).coeff i)).isOpen
  let W : X.Opens := W₀
  let b := AffineSpace.map ι W.ι
  have hpb := AffineSpace.isPullback_map (n:=ι) W.ι
  have : IsOpenImmersion b := MorphismProperty.of_isPullback hpb.flip inferInstance
  refine ⟨b.opensRange,?_,?_⟩
  · have hr := Scheme.image_preimage_eq_of_isPullback hpb.flip (Set.univ : Set W.toScheme)
    simp only [Set.preimage_univ,Set.image_univ,W.range_ι] at hr
    exact hr.ge hxW
  exact (MorphismProperty.arrow_mk_iso_iff @AlgebraicGeometry.IsFinite
    (morphismRestrictOpensRange _ b)).mpr (Cone.evalFiniteChart s hm j i W hw hV)

/-- Simultaneous evaluation over a base scheme. -/
def coordinates (π : X ⟶ B) : L.total ⟶ 𝔸(ι; B) :=
  AffineSpace.homOfVector (L.proj ≫ π) (fun j => L.eval (s j))

@[reassoc (attr := simp)]
theorem coordinates_proj (π : X ⟶ B) : L.coordinates s π ≫ 𝔸(ι; B) ↘ B = L.proj ≫ π :=
  AffineSpace.homOfVector_over _ _

@[simp] theorem coordinates_coord (π : X ⟶ B) (j : ι) :
    (L.coordinates s π).appTop (AffineSpace.coord B j) = L.eval (s j) :=
  AffineSpace.homOfVector_appTop_coord _ _ _

/-- Compose with the proper base change of X → B. -/
theorem properEval (π : X ⟶ B) [IsProper π] (hm : 0 < m)
    (hs : ∀ x : X, ∃ j, (s j).NonzeroAt x) :
    IsProper (L.coordinates s π) := by
  unfold coordinates
  have := L.finiteEval s hm hs
  have : IsProper (AffineSpace.map ι π) :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n:=ι) π).flip inferInstance
  have he : AffineSpace.homOfVector (L.proj ≫ π) (fun j => L.eval (s j)) =
      L.evalFamily s ≫ AffineSpace.map ι π := by
    apply AffineSpace.hom_ext
    · rw [AffineSpace.homOfVector_over,Category.assoc,AffineSpace.map_over,
        ← Category.assoc,evalFamily_proj]
    intro j
    rw [AffineSpace.homOfVector_appTop_coord,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,
      AffineSpace.map_appTop_coord,evalFamily_coord]
  rw [he]
  infer_instance

end BCHM.BPF.Line
end
