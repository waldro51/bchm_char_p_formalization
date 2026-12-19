module
public import BCHM.Types.Comparison
import BCHM.Session5.MovActions
import BCHM.Session2.Primitive
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! Extend a map from the generic point using regularity on affine
target charts. The target point need not be the generic point of the
target variety. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExtension
variable {k : Type u} [Field k] {X Y Z : Variety k}

theorem liftRing {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* C) (g : B →+* C) (hg : Function.Injective g)
    (h : ∀ a, ∃ b, g b = f a) : ∃ t : A →+* B, ∀ a, g (t a) = f a := by
  choose t ht using h
  exact ⟨⟨⟨⟨t,hg (by rw [ht,map_one,map_one])⟩,fun a b => hg
    (by rw [ht,map_mul,map_mul,ht,ht])⟩,hg (by rw [ht,map_zero,map_zero]),
    fun a b => hg (by rw [ht,map_add,map_add,ht,ht])⟩,ht⟩

def extendsPoint (x : Z.S) (v : Z.S.presheaf.stalk x →+* X.F) (π : X.S ⟶ Z.S) : Prop :=
  X.S.fromSpecStalk (genericPoint X.S) ≫ π =
    Spec.map (CommRingCat.ofHom v) ≫ Z.S.fromSpecStalk x

theorem onChart (hx : IsNormal X.S) {U : X.S.Opens} (hu : genericPoint X.S ∈ U)
    {V : Z.S.Opens} (hV : IsAffineOpen V) {x : Z.S} (h : x ∈ V)
    (v : Z.S.presheaf.stalk x →+* X.F)
    (hr : ∀ s : Γ(Z.S,V), ∀ y ∈ U, Reg y (v (Z.S.presheaf.germ V x h s))) :
    ∃ f : U.toScheme ⟶ Z.S, U.fromSpecStalkOfMem _ hu ≫ f =
      Spec.map (CommRingCat.ofHom v) ≫ Z.S.fromSpecStalk x := by
  have : Nonempty U := ⟨⟨_,hu⟩⟩
  obtain ⟨t,ht⟩ := liftRing (v.comp (Z.S.presheaf.germ V x h).hom)
    (X.S.germToFunctionField U).hom (X.S.germToFunctionField_injective U)
    (fun a => (regularInCodimensionOne hx U _ fun P hp =>
      Primitive.nonnegative (hr a _ hp) (specializes_refl _)).exists)
  let a := CommRingCat.ofHom t
  let b := CommRingCat.ofHom v
  have he : Z.S.presheaf.germ V x h ≫ b =
      a ≫ X.S.presheaf.germ U (genericPoint X.S) hu :=
    CommRingCat.hom_ext (RingHom.ext fun s => (ht s).symm)
  refine ⟨U.toSpecΓ ≫ Spec.map a ≫ hV.fromSpec,?_⟩
  rw [Scheme.Opens.fromSpecStalkOfMem_toSpecΓ_assoc,← Category.assoc,← Spec.map_comp,
    ← he,Spec.map_comp,Category.assoc,← Scheme.Opens.fromSpecStalkOfMem_toSpecΓ,
    Category.assoc,IsAffineOpen.toSpecΓ_fromSpec,Scheme.Opens.fromSpecStalkOfMem_ι]

theorem extend (hx : IsNormal X.S) (x : Z.S) (v : Z.S.presheaf.stalk x →+* X.F)
    (U : Bool → X.S.Opens) (hu : ∀ i, genericPoint X.S ∈ U i)
    (hc : U true ⊔ U false = ⊤)
    (V : Bool → Z.S.Opens) (hv : ∀ i, IsAffineOpen (V i)) (h : ∀ i, x ∈ V i)
    (hr : ∀ i, ∀ s : Γ(Z.S,V i), ∀ y ∈ U i, Reg y (v (Z.S.presheaf.germ _ x (h i) s))) :
    ∃ π, extendsPoint x v π := by
  let A : ULift.{u} Bool → X.S.Opens := fun i => U i.down
  have hi : iSup A = ⊤ := by
    apply top_unique
    rw [← hc]
    exact sup_le (le_iSup A ⟨true⟩) (le_iSup A ⟨false⟩)
  exact NV.glueGeneric A hi (fun i => hu i.down) _
    (fun i => onChart hx (hu i.down) (hv i.down) (h i.down) v (hr i.down))

theorem centre {x : Z.S} {v : Z.S.presheaf.stalk x →+* X.F} [IsLocalHom v]
    {π : X.S ⟶ Z.S} (he : extendsPoint x v π) : π (genericPoint X.S) = x := by
  have h : Spec.map (CommRingCat.ofHom v) (IsLocalRing.closedPoint X.S.functionField) =
      IsLocalRing.closedPoint (Z.S.presheaf.stalk x) := by
    apply PrimeSpectrum.ext
    ext a
    change v a ∈ IsLocalRing.maximalIdeal X.S.functionField ↔
      a ∈ IsLocalRing.maximalIdeal _
    rw [IsLocalRing.mem_maximalIdeal,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
      mem_nonunits_iff,isUnit_map_iff v]
  have e := congrArg (fun f : Spec X.S.functionField ⟶ Z.S =>
    f (IsLocalRing.closedPoint X.S.functionField)) he
  change π (X.S.fromSpecStalk (genericPoint X.S) (IsLocalRing.closedPoint
      (X.S.presheaf.stalk (genericPoint X.S)))) =
    Z.S.fromSpecStalk x (Spec.map (CommRingCat.ofHom v)
      (IsLocalRing.closedPoint X.S.functionField)) at e
  rwa [h,Scheme.fromSpecStalk_closedPoint,Scheme.fromSpecStalk_closedPoint] at e

theorem restrict {x : Z.S} {v : Z.S.presheaf.stalk x →+* X.F} [IsLocalHom v]
    {π : X.S ⟶ Z.S} (he : extendsPoint x v π) (r : Z.S.presheaf.stalk x) :
    RestrictsFunction π (algebraMap _ Z.S.functionField r) (v r) := by
  have hx := centre he
  subst x
  have e : π.stalkMap (genericPoint X.S) = CommRingCat.ofHom v := by
    apply Spec.map_injective
    apply (cancel_mono (Z.S.fromSpecStalk _)).mp
    rw [Scheme.SpecMap_stalkMap_fromSpecStalk]
    exact he
  exact ⟨r,rfl,by rw [e];rfl⟩

end BCHM.Comparison.PencilExtension
end
