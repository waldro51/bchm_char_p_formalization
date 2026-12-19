module

public import BCHM.Session5.NullBase
public import BCHM.Session5.TrivialImage
public import BCHM.Session5.DesFibreTransport
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
import BCHM.Session2.ResolutionProduct
import BCHM.Session4.DirSNC
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Geometric.BirationalIsomorphismLocus
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! A projective modification induces a modification between the
normalizations of corresponding very general fibres. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.GeneralFibre
variable {k : Type u} [Field k] {X Y W Z V T : Variety k}

lemma projectiveFibre {f : W.S ⟶ V.S} {y : V.S} (F : NormalizedFibre f y) :
    ProjectiveOver (F.a.f ≫ F.i) := by
  have := F.closed
  exact ⟨IsProjectiveMorphism.comp F.a.projective.1 (Resolution.finiteProjective F.i),
    by rw [Category.assoc,F.overK,F.a.projective.2]⟩

lemma imageBirational (d : Modification W X) {r : X.S ⟶ V.S} {y : V.S}
    (F : NormalizedFibre (d.f ≫ r) y)
    (hd : IsoAt d.f (d.f ((F.a.f ≫ F.i) (genericPoint F.F.S))))
    {i : Y.S ⟶ X.S} {q : F.F.S ⟶ Y.S} (he : q ≫ i = (F.a.f ≫ F.i) ≫ d.f)
    (hs : Function.Surjective q) : IsBirational q := by
  have := F.closed
  have : Surjective q := ⟨hs⟩
  let η := genericPoint F.F.S
  have ha := F.a.birational.isIso_stalkMap η (by rw [genericPoints_eq_singleton]; rfl)
  have hp := Directed.iso_stalk d _ hd
  have hsurj : Function.Surjective ((q ≫ i).stalkMap η) := by
    rw [he, Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp]
    exact (((ConcreteCategory.isIso_iff_bijective _).mp ha).2.comp
      (F.i.stalkMap_surjective _)).comp ((ConcreteCategory.isIso_iff_bijective _).mp hp).2
  rw [Scheme.Hom.stalkMap_comp] at hsurj
  refine Resolution.generic_birational q (map_genericPoint_of_isDominant q) ?_
  let _ := (isField_stalk_map_genericPoint q).toField
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(q.stalkMap (genericPoint F.F.S)).hom.injective,Function.Surjective.of_comp hsurj⟩

lemma modificationLift (B : NormalBase Y) {q : T.S ⟶ Y.S}
    (hq : ProjectiveOver q) (hs : Function.Surjective q) (hb : IsBirational q)
    (ht : IsNormal T.S) : ∃ m : Modification T B.V, m.f ≫ B.a.f = q := by
  obtain ⟨p,he,_⟩ := B.lift _ q ht hs
  have : Surjective p := ⟨B.onto hq hs he⟩
  have := B.a.projective.1.isSeparated
  have hpr : ProjectiveOver p := ⟨IsProjectiveMorphism.of_comp p B.a.f (by rw [he]; exact hq.1),
    by rw [← B.a.projective.2,← Category.assoc,he,hq.2]⟩
  have hη := map_genericPoint_of_isDominant p
  have hi : IsBirational p := by
    refine Resolution.generic_birational p hη ?_
    have hc : IsBirational (p ≫ B.a.f) := he.symm ▸ hb
    have hc' := hc.isIso_stalkMap (genericPoint T.S) (by rw [genericPoints_eq_singleton]; rfl)
    rw [Scheme.Hom.stalkMap_comp] at hc'
    have hh := B.a.birational.isIso_stalkMap (p (genericPoint T.S))
      (by rw [genericPoints_eq_singleton,hη]; rfl)
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ (B.a.f.stalkMap (p (genericPoint T.S)))
      (p.stalkMap (genericPoint T.S)) hh hc'
  obtain ⟨m,hm⟩ := Resolution.modification_of_birational p hpr hi
  exact ⟨m,by rw [hm,he]⟩

lemma fibreModel (d : Modification W X) (r : X.S ⟶ V.S) (hr : ProjectiveOver r) :
    VeryGeneral V fun y => ∀ F : NormalizedFibre (d.f ≫ r) y,
      ∃ (G : NormalizedFibre r y) (m : Modification F.F G.F),
        (F.a.f ≫ F.i) ≫ d.f = m.f ≫ G.a.f ≫ G.i := by
  obtain ⟨O,ho,hi⟩ := Resolution.iso_generic d
  have hg : ProjectiveOver (d.f ≫ r) :=
    ⟨IsProjectiveMorphism.comp d.projective.1 hr.1,by rw [Category.assoc,hr.2,d.projective.2]⟩
  have hu (x : W.S) (h : Order.coheight x ≤ (0 : ℕ)) : x ∈ d.f ⁻¹ᵁ O := by
    have h₀ : Order.coheight x = 0 := le_antisymm (by simpa using h) bot_le
    have hη : x = genericPoint W.S :=
      ((genericPoint_specializes x).antisymm ((Order.coheight_eq_zero.mp h₀)
        (genericPoint_specializes x))).eq.symm
    change d.f x ∈ O
    rw [hη,generic]
    exact ho
  refine (avoids (d.f ≫ r) hg _ 0 hu).imp fun y hm F => ?_
  have hd : IsoAt d.f (d.f ((F.a.f ≫ F.i) (genericPoint F.F.S))) := by
    refine ⟨O,hm F _ ?_,hi⟩
    rw [Order.coheight_eq_zero.mpr
      (show IsMax (genericPoint F.F.S) from fun _ _ => genericPoint_specializes _)]
    simp
  have he := projectiveFibre F
  have hp : ProjectiveOver ((F.a.f ≫ F.i) ≫ d.f) :=
    ⟨IsProjectiveMorphism.comp he.1 d.projective.1,by rw [Category.assoc,d.projective.2,he.2]⟩
  obtain ⟨Y,i,q,hi,hc,hq,hs⟩ := NV.closedImage hp
  have him : Set.range i = r ⁻¹' {y} := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨t,rfl⟩ := hs x
      rw [← Scheme.Hom.comp_apply,hq]
      exact (NR.normalizedFibreRange F).le (Set.mem_range_self t)
    obtain ⟨x,rfl⟩ := Resolution.surjective d z
    intro hx
    obtain ⟨t,ht⟩ := (NR.normalizedFibreRange F).ge (show x ∈ (d.f ≫ r) ⁻¹' {y} from hx)
    exact ⟨q t,by rw [← Scheme.Hom.comp_apply,hq,Scheme.Hom.comp_apply,ht]⟩
  have hq' := projectiveOnImage hi hq hp
  obtain ⟨B⟩ := normalBaseExists Y
  obtain ⟨m,hm⟩ := modificationLift B hq' hs (imageBirational d F hd hq hs) F.normal
  refine ⟨⟨Y,i,hc,him,hi.2,B.V,B.normal,B.projects (projectiveImage hq' hs F.proper),
    B.a,B.finite⟩,m,?_⟩
  change _ = m.f ≫ B.a.f ≫ i
  rw [← Category.assoc,hm,hq]

lemma isoComposite (a : Modification W X) (b : Modification Y W) (hx : IsNormal X.S)
    (x : W.S) (ha : IsoAt a.f (a.f x)) (hb : IsoAt b.f x) :
    IsoAt (chainMod b a).f (a.f x) := by
  obtain ⟨y,rfl⟩ := Resolution.surjective b x
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  have := IsNormal.stalk_normal (a.f (b.f y))
  have := isProper_of_isProjectiveMorphism _ (chainMod b a).projective.1
  refine exists_isIso_restrict_of_finite_fiber_of_normal _ (chainMod b a).birational _
    ((Set.finite_singleton y).subset ?_)
  intro t ht
  exact (Directed.iso_injective b hb (Directed.iso_injective a ha ht).symm).symm

end BCHM.NV.GeneralFibre
end
