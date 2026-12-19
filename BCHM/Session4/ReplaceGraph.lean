module

public import BCHM.Session4.ReplaceCover
public import BCHM.Session2.ResolutionPencilGraph
public import BCHM.Session2.ResolutionGraph
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X Y U O W : Variety k}
    {π : X.S ⟶ U.S} {L : Divisor X} {R : Quotient π L} {A : LocalStart R}
    {T : LocalReplacement A}

/-- A common normal graph respecting the given dense open and a
prescribed modification of the first model. -/
theorem chartGraph (r : Modification W X) (g : Y.S ⟶ U.S)
    (hπ : ProjectiveOver π) (hg : ProjectiveOver g)
    (i : O.S ⟶ X.S) (j : O.S ⟶ Y.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : i ≫ π = j ≫ g) :
    ∃ (Z : Variety k) (a : Modification Z W) (b : Modification Z Y),
      IsNormal Z.S ∧ a.f ≫ r.f ≫ π = b.f ≫ g ∧
      (∀ (z : Z.S) (x : O.S), r.f (a.f z) = i x ↔ b.f z = j x) ∧
      ∃ p : Spec Z.S.functionField ⟶ O.S,
        p ≫ i = Z.S.fromSpecStalk (genericPoint Z.S) ≫ a.f ≫ r.f ∧
        p ≫ j = Z.S.fromSpecStalk (genericPoint Z.S) ≫ b.f := by
  let e := (fieldPull i).symm.trans r.pull
  let f := (fieldPull j).trans e
  have hi : genericMap O e ≫ i = genericMap X r.pull :=
    genericMap_open i e _ fun t => congrArg r.pull ((fieldPull i).symm_apply_apply t)
  have hj : genericMap O e ≫ j = genericMap Y f :=
    genericMap_open j e _ fun _ => rfl
  have he : W.S.fromSpecStalk (genericPoint W.S) ≫ r.f ≫ π =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Y.S.fromSpecStalk (genericPoint Y.S) ≫ g := by
    rw [← Category.assoc,r.generic]
    change genericMap X r.pull ≫ π = _
    rw [← hi,Category.assoc,h,← Category.assoc,hj]
    exact Category.assoc _ _ _
  have hp : ProjectiveOver (r.f ≫ π) :=
    ⟨IsProjectiveMorphism.comp r.projective.1 hπ.1,by rw [Category.assoc,hπ.2,r.projective.2]⟩
  obtain ⟨Z,a,b,hz,hab,hf⟩ := Comparison.PencilGraph.common _ _ hp hg f he
  let p := genericMap O (e.trans a.pull)
  have hi' : p ≫ i = Z.S.fromSpecStalk (genericPoint Z.S) ≫ a.f ≫ r.f := by
    rw [← Category.assoc,a.generic]
    change p ≫ i = genericMap W a.pull ≫ r.f
    rw [genericMap_comp r.f r.pull r.generic a.pull (r.pull.trans a.pull) (fun _ => rfl)]
    exact genericMap_open i _ _ (fun t => congrArg (fun s => a.pull (r.pull s))
      ((fieldPull i).symm_apply_apply t))
  have hj' : p ≫ j = Z.S.fromSpecStalk (genericPoint Z.S) ≫ b.f := by
    rw [b.generic]
    exact genericMap_open j (e.trans a.pull) b.pull hf
  refine ⟨Z,a,b,hz,hab,?_,p,hi',hj'⟩
  intro z x
  exact ⟨agreeOnChart i j (a.f ≫ r.f) b.f p hi' hj' z x,
    agreeOnChart j i b.f (a.f ≫ r.f) p hj' hi' z x⟩

def target (G : Gluing T) (hn : IsNormal G.Y) (hp : IsHProjective G.v) : Variety k := by
  have := gluedIntegral G hn
  have := isProper_of_isProjectiveMorphism _ hp
  have := LocallyOfFiniteType.isLocallyNoetherian G.v
  exact ⟨G.Y,G.v ≫ U.toSpec,Resolution.quasiProjective_comp G.v hp⟩

theorem chartTarget (G : Gluing T) (hn : IsNormal G.Y) (hp : IsHProjective G.v)
    (hπ : ProjectiveOver π) :
    ∃ (Z : Variety k) (a : Modification Z R.W) (b : Modification Z (target G hn hp)),
      IsNormal Z.S ∧ a.f ≫ R.b ≫ R.v = b.f ≫ G.v ∧
      ∀ (z : Z.S) (x : G.O.S), R.a.f (a.f z) = G.i x ↔ b.f z = G.j x := by
  have := G.openMaps.1
  let j : G.O.S ⟶ (target G hn hp).S := G.j
  have hj : IsOpenImmersion j := G.openMaps.2.1
  have hg : ProjectiveOver (X := target G hn hp) G.v := ⟨hp,rfl⟩
  obtain ⟨Z,a,b,hz,he,ha,_⟩ := chartGraph (Y := target G hn hp) R.a G.v hπ hg G.i j G.maps.1
  rw [R.comm] at he
  exact ⟨Z,a,b,hz,he,ha⟩

end BCHM.BPF.Patch
end
