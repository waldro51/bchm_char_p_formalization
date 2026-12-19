module

public import BCHM.Types.GenericFibre

/-! The structural map and the constant image on the normalized geometric
generic fibre. The scalar map is chosen via full faithfulness of Spec. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Generic
variable {k Ω : Type u} [Field k] [Field Ω] {X U : Variety k}
  {T : Variety Ω} {π : X.S ⟶ U.S}

abbrev Normalized.map (F : Normalized π T) : T.S ⟶ X.S :=
  F.j ≫ pullback.fst π (point U F.i)

lemma Normalized.over_point (F : Normalized π T) :
    F.map ≫ π = T.toSpec ≫ point U F.i := by
  rw [Normalized.map,Category.assoc,pullback.condition,← Category.assoc,F.over]

theorem Normalized.scalars (F : Normalized π T) (hπ : ProjectiveOver π) :
    ∃ e : k →+* Ω, F.map ≫ X.toSpec = T.toSpec ≫ Spec.map (CommRingCat.ofHom e) := by
  obtain ⟨g,hg⟩ := Spec.map_surjective (point U F.i ≫ U.toSpec)
  refine ⟨g.hom,?_⟩
  rw [← hπ.2,← Category.assoc,F.over_point,Category.assoc,← hg]
  rfl

theorem Normalized.constant (F : Normalized π T) (x y : T.S) : π (F.map x) = π (F.map y) := by
  rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,F.over_point,
    Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,Subsingleton.elim (T.toSpec x) (T.toSpec y)]

end BCHM.Generic
end
