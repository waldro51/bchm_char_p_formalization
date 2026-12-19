module

public import BCHM.Session5.GraphOpen
public import BCHM.Session5.DesModels
import BCHM.Session1.Restriction
import BCHM.Session2.ResolutionStalk

/-! The graph need be an isomorphism only at the generic image of the
test curve. No lift of the curve to the auxiliary modification is needed. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Projection
open Session1 NV
variable {k : Type u} [Field k] {X Y Z T W C : Variety k}

private theorem through {f : X.S ⟶ Y.S} {g : Y.S ⟶ Z.S}
    {u : Z.F} {v : Y.F} {w : X.F}
    (hu : RestrictsFunction g u v) (hw : RestrictsFunction (f ≫ g) u w) :
    RestrictsFunction f v w := by
  obtain ⟨t,ht,he⟩ := hw
  let η := genericPoint X.S
  have h := restrict_germ g (f η) t
  change algebraMap (Z.S.presheaf.stalk (g (f η))) Z.S.functionField t = u at ht
  rw [ht] at h
  refine ⟨g.stalkMap (f η) t,restrict_unique h hu,?_⟩
  rw [Scheme.Hom.stalkMap_comp] at he
  exact he

private theorem along {f : X.S ⟶ Y.S} {g : Y.S ⟶ Z.S}
    {u : Z.F} {v : Y.F} {w : X.F} {x : Z.S}
    (hs : (f ≫ g) (genericPoint X.S) ⤳ x)
    (hu : ∃ z : Z.S.presheaf.stalk x, algebraMap _ Z.S.functionField z = u)
    (hv : RestrictsFunction g u v) (hw : RestrictsFunction f v w) :
    RestrictsFunction (f ≫ g) u w := by
  obtain ⟨z,rfl⟩ := hu
  let t := Z.S.presheaf.stalkSpecializes hs z
  have he : algebraMap _ Z.S.functionField t =
      algebraMap (Z.S.presheaf.stalk x) Z.S.functionField z :=
    congrArg (fun a => (a : Z.S.presheaf.stalk x ⟶ Z.S.functionField) z)
      (Z.S.presheaf.stalkSpecializes_comp (genericPoint_specializes _) hs)
  have h : RestrictsFunction (f ≫ g)
      (algebraMap _ Z.S.functionField z) ((f ≫ g).stalkMap (genericPoint X.S) t) :=
    ⟨t,he,rfl⟩
  exact ⟨t,he,restrict_unique (through hv h) hw⟩

theorem pointAbove (a : Modification T W) (i : Modification Z X)
    {f : W.S ⟶ X.S} {h : T.S ⟶ Z.S} {l : C.S ⟶ Z.S} {c : C.S ⟶ W.S}
    (hh : h ≫ i.f = a.f ≫ f) (hl : l ≫ i.f = c ≫ f)
    (hi : IsoAt i.f (i.f (l (genericPoint C.S)))) :
    h (genericPoint T.S) ⤳ l (genericPoint C.S) := by
  obtain ⟨t,ht⟩ := Resolution.surjective a (c (genericPoint C.S))
  have he : h t = l (genericPoint C.S) := by
    apply pointUnique hi
    change (h ≫ i.f) t = (l ≫ i.f) (genericPoint C.S)
    rw [hh,hl,Scheme.Hom.comp_apply,ht]
    rfl
  exact he ▸ (genericPoint_specializes t).map h.continuous

theorem transfer (a : Modification T W) (i : Modification Z X)
    {f : W.S ⟶ X.S} {h : T.S ⟶ Z.S} {l : C.S ⟶ Z.S} {c : C.S ⟶ W.S}
    (hh : h ≫ i.f = a.f ≫ f) (hl : l ≫ i.f = c ≫ f)
    (hi : IsoAt i.f (i.f (l (genericPoint C.S))))
    (b : Z.S ⟶ Y.S) {u : Y.F} {y : T.F} {r : C.F}
    (hy : RestrictsFunction (h ≫ b) u y) (hr : RestrictsFunction (l ≫ b) u r) :
    ∃ z : W.F, a.pull z = y ∧ RestrictsFunction c z r := by
  let η := genericPoint C.S
  let x := l η
  have hs := pointAbove a i hh hl hi
  have : IsIso (i.f.stalkMap x) := by
    obtain ⟨V,hV,he⟩ := hi
    exact (MorphismProperty.arrow_mk_iso_iff (P := .isomorphisms _)
      (morphismRestrictStalkMap i.f V ⟨x,hV⟩)).mp (((isIso_iff_isIso_stalkMap _).mp he).2 _)
  obtain ⟨s,hs',_⟩ := id hr
  obtain ⟨t,ht⟩ := (ConcreteCategory.bijective_of_isIso (i.f.stalkMap x)).2 (b.stalkMap x s)
  let v := algebraMap _ X.S.functionField t
  let w := algebraMap _ Z.S.functionField (b.stalkMap x s)
  have hv : RestrictsFunction i.f v w := by
    have hi' := restrict_germ i.f x t
    rw [ht] at hi'
    exact hi'
  have hu : RestrictsFunction b u w := by
    have hb := restrict_germ b x s
    change algebraMap (Y.S.presheaf.stalk (b x)) Y.S.functionField s = u at hs'
    rw [hs'] at hb
    exact hb
  have hy' : RestrictsFunction (h ≫ i.f) v y :=
    along (hs.map i.f.continuous) ⟨t,rfl⟩ hv (through hu hy)
  have hr' : RestrictsFunction (l ≫ i.f) v r :=
    along (specializes_refl (i.f x)) ⟨t,rfl⟩ hv (through hu hr)
  rw [hh] at hy'
  rw [hl] at hr'
  obtain ⟨z,hz,_⟩ := id hr'
  have hf := restrict_germ f (c η) z
  change algebraMap (X.S.presheaf.stalk (f (c η))) X.S.functionField z = v at hz
  rw [hz] at hf
  exact ⟨_,(restrictFunctionMod a _ _).mp (through hf hy'),through hf hr'⟩

end BCHM.NR.Projection
end
