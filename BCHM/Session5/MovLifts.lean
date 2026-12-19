module

public import BCHM.Session5.MovDegrees
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IsoOverDenseOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import StacksFrontier.AlgebraicGeometry.Morphisms.GraphClosure
import StacksFrontier.AlgebraicGeometry.Variety.Geometric.BirationalIsomorphismLocusDVR

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y W U Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

private theorem curve_model_isIso (C : Curve X)
    {T : Scheme.{u}} [IsReduced T] (p : T ⟶ C.T.S) [IsProper p] (hp : IsBirational p) :
    IsIso p := by
  have := C.T.compact
  have : AlgebraicGeometry.IsNoetherian C.T.S := {}
  have := C.normal
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := .isomorphisms Scheme)
  intro x
  have hd : ringKrullDim (C.T.S.presheaf.stalk x) ≤ 1 := by
    rw [ringKrullDim_stalk_eq_coheight, ← C.dim, topologicalKrullDim,
      Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := C.T.S))]
    exact Order.coheight_le_krullDim _
  have := IsNormal.stalk_normal x
  exact exists_isIso_restrict_of_finite_fiber_of_normal p hp x
    (finite_preimage_singleton_of_isBirational_of_ringKrullDim_stalk_le_one p hp x hd)

/-- A rational lift of a normal curve along a proper morphism extends over
every point. The closure of its graph projects isomorphically. -/
theorem liftCurveOverOpen (C : Curve X) (q : W.S ⟶ X.S) [IsProper q]
    (O : X.S.Opens) (hO : C.f (genericPoint C.T.S) ∈ O) [IsIso (q ∣_ O)] :
    ∃ h : C.T.S ⟶ W.S, h ≫ q = C.f := by
  have := C.T.compact
  have : AlgebraicGeometry.IsNoetherian C.T.S := {}
  let V := C.f ⁻¹ᵁ O
  have hv : genericPoint C.T.S ∈ V := hO
  have hd : Dense (V : Set C.T.S) := V.isOpen.dense ⟨_,hv⟩
  have : NoetherianSpace V.toScheme := NoetherianSpace.set (V : Set C.T.S)
  let g := C.f ∣_ O ≫ inv (q ∣_ O) ≫ (q ⁻¹ᵁ O).ι
  have hg : g ≫ q = V.ι ≫ C.f := by
    unfold g
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι,
      IsIso.inv_hom_id_assoc, morphismRestrict_ι]
  let p := OpenGraphClosure.projection C.f q V g hg
  let r := OpenGraphClosure.secondProjection C.f q V g hg
  have := OpenGraphClosure.isIntegral_closure C.f q V g hg hd
  have := OpenGraphClosure.isIso_projection_restrict C.f q V g hg
  have hi : IsIso (p ∣_ V) := by
    unfold p morphismRestrict
    infer_instance
  have hb : IsBirational p := by
    apply isBirational_of_isIso_morphismRestrict p V hi
    · rw [genericPoints_eq_singleton]
      rintro _ (rfl : _ = genericPoint _)
      obtain ⟨t, ht⟩ := (p ∣_ V).homeomorph.surjective ⟨_, hv⟩
      exact ((genericPoint_spec _).specializes (Set.mem_univ t.val)).mem_open
        (p ⁻¹ᵁ V).isOpen t.property
    · rw [genericPoints_eq_singleton]
      rintro _ (rfl : _ = genericPoint _)
      exact hv
  have := curve_model_isIso C p hb
  have he : r ≫ q = p ≫ C.f := by
    unfold r p OpenGraphClosure.secondProjection OpenGraphClosure.projection
    rw [Category.assoc, Category.assoc, CategoryTheory.Limits.pullback.condition]
  exact ⟨inv p ≫ r, by rw [Category.assoc, he, IsIso.inv_hom_id_assoc]⟩

theorem isoOpenOfBirational (q : W.S ⟶ X.S) [IsProper q] (hb : IsBirational q) :
    ∃ O : X.S.Opens, (O : Set X.S).Nonempty ∧ IsIso (q ∣_ O) := by
  have := X.compact
  have := W.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  have : AlgebraicGeometry.IsNoetherian W.S := {}
  have : Finite (irreducibleComponents X.S) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  have : Finite (irreducibleComponents W.S) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  obtain ⟨O, hd, hi⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational q hb
    (Or.inl inferInstance) (Or.inl ⟨inferInstance, inferInstance⟩)
  exact ⟨O, hd.nonempty, hi⟩

theorem graphDegreeOfConstant (G : Polarized π) (C : Curve X) (h : C.T.S ⟶ G.W.S)
    (hh : Lifts G.toMapGraph C h) (hc : ∀ x y, G.b (h x) = G.b (h y)) :
    GraphDegree G C 0 := by
  refine ⟨h, hh, 0, ?_, by simp⟩
  obtain ⟨n, w, D, hw, he⟩ := G.ample
  refine ⟨n+1, w, D, fun _ => 0, ?_, he, by simp⟩
  intro i
  let f := h ≫ G.b
  have hd := (hw i).2.1
  obtain ⟨V, t, hm, ht⟩ := hd (f (genericPoint C.T.S))
  refine ⟨hd, fun _ => ⟨⊤, 1, trivial, one_ne_zero, fun P _ => by simp [ord]⟩,
    t, 1, ⟨V, hm, ht⟩, one_ne_zero, fun E => ?_⟩
  have hme : f E.val ∈ V := (show f E.val = f (genericPoint C.T.S) from hc _ _).symm ▸ hm
  exact ⟨t, 1, ⟨V, hme, ht⟩, ⟨1, by rw [map_one, div_self ht.1],
    map_one (f.stalkMap _).hom⟩, one_ne_zero, by simp [ord]⟩

end BCHM.NV
