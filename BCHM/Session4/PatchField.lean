module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.PullbackCarrier

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]

/-- The field isomorphism of an open immersion, with no projectivity
or base-field hypothesis on either of the schemes. -/
theorem fieldIsoExists (i : X ⟶ Y) [IsOpenImmersion i] :
    ∃ e : Y.functionField ≅ X.functionField,
      X.fromSpecStalk (genericPoint X) ≫ i =
        Spec.map e.hom ≫ Y.fromSpecStalk (genericPoint Y) := by
  have h := genericPoint_eq_of_isOpenImmersion i
  change ∃ e : Y.presheaf.stalk (genericPoint Y) ≅ X.presheaf.stalk (genericPoint X),
    X.fromSpecStalk (genericPoint X) ≫ i = Spec.map e.hom ≫ Y.fromSpecStalk (genericPoint Y)
  generalize h' : genericPoint Y = y
  rw [← h] at h'
  subst y
  exact ⟨asIso (i.stalkMap (genericPoint X)),(Scheme.SpecMap_stalkMap_fromSpecStalk i).symm⟩

def fieldIso (i : X ⟶ Y) [IsOpenImmersion i] : Y.functionField ≅ X.functionField :=
  (fieldIsoExists i).choose

def fieldPull (i : X ⟶ Y) [IsOpenImmersion i] : Y.functionField ≃+* X.functionField :=
  (fieldIso i).commRingCatIsoToRingEquiv

theorem fieldIso_spec (i : X ⟶ Y) [IsOpenImmersion i] :
    X.fromSpecStalk (genericPoint X) ≫ i =
      Spec.map (fieldIso i).hom ≫ Y.fromSpecStalk (genericPoint Y) :=
  (fieldIsoExists i).choose_spec

theorem fieldPull_congr {i j : X ⟶ Y} [IsOpenImmersion i] [IsOpenImmersion j]
    (h : i = j) (a : Y.functionField) : fieldPull i a = fieldPull j a := by
  subst j
  rfl

theorem fieldPull_comp (i : X ⟶ Y) (j : Y ⟶ Z) [IsOpenImmersion i] [IsOpenImmersion j]
    (a : Z.functionField) : fieldPull (i ≫ j) a = fieldPull i (fieldPull j a) := by
  have h : (fieldIso (i ≫ j)).hom = (fieldIso j).hom ≫ (fieldIso i).hom := by
    apply Spec.map_injective
    rw [← cancel_mono (Z.fromSpecStalk (genericPoint Z))]
    rw [← fieldIso_spec,← Category.assoc,fieldIso_spec i,Category.assoc,fieldIso_spec j,
      Spec.map_comp,Category.assoc]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a

theorem fieldPull_stalk (i : X ⟶ Y) [IsOpenImmersion i] (x : X)
    (a : Y.presheaf.stalk (i x)) :
    algebraMap _ X.functionField (i.stalkMap x a) =
      fieldPull i (algebraMap _ Y.functionField a) := by
  have hx : genericPoint X ⤳ x := genericPoint_specializes _
  have hy : genericPoint Y ⤳ i x := genericPoint_specializes _
  have he : i.stalkMap x ≫ X.presheaf.stalkSpecializes hx =
      Y.presheaf.stalkSpecializes hy ≫ (fieldIso i).hom := by
    apply Spec.map_injective
    rw [← cancel_mono (Y.fromSpecStalk (i x))]
    simp only [Spec.map_comp,Category.assoc,Scheme.SpecMap_stalkMap_fromSpecStalk,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk,fieldIso_spec i]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) a

/-- A rational value in a chart has the indicated unit status in the
ambient local ring if and only if this holds in the chart. -/
def Value (x : X) (s : X.functionField) (p : Prop) : Prop :=
  ∃ b : X.presheaf.stalk x, algebraMap _ X.functionField b = s ∧ (p ↔ IsUnit b)

theorem value_open (i : X ⟶ Y) [IsOpenImmersion i] (x : X) (s : Y.functionField)
    (p : Prop) : Value (i x) s p ↔ Value x (fieldPull i s) p := by
  constructor
  · rintro ⟨b,rfl,hb⟩
    exact ⟨_,fieldPull_stalk i x b,hb.trans (isUnit_map_iff (i.stalkMap x).hom b).symm⟩
  · rintro ⟨b,he,hb⟩
    obtain ⟨a,rfl⟩ := (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv.surjective b
    exact ⟨a,(fieldPull i).injective ((fieldPull_stalk i x a).symm.trans he),
      hb.trans (isUnit_map_iff (i.stalkMap x).hom a)⟩

end BCHM.BPF.Patch
end
