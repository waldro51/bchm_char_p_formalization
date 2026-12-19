module

public import BCHM.Session5.TensorNormal
import StacksFrontier.RingTheory.GeometricallyIntegral.Defs
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-! Normality of products over an algebraically closed field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct Classical
universe u
namespace BCHM.NR.Product
variable {k : Type u} [Field k] [IsAlgClosed k]

theorem geometric {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsIntegral X] :
    GeometricallyIntegral f := by
  have := geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k X f
  have := geometricallyReduced_of_isReduced f
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible f

theorem tensor_normal (k A B : Type u) [Field k] [IsAlgClosed k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [IsDomain A] [IsDomain B]
    (ha : Algebra.IsGeometricallyNormal k A) (hb : Algebra.IsGeometricallyNormal k B) :
    IsNormalRing (A ⊗[k] B) := by
  let F := FractionRing A
  let G := FractionRing B
  have hi : Algebra.IsGeometricallyIntegral k F :=
    geometric (Spec.map (CommRingCat.ofHom (algebraMap k F)))
  have : IsDomain (F ⊗[k] G) :=
    (Algebra.isGeometricallyIntegral_iff_isDomain_tensorProduct k F).mp hi G
  exact (normal_of_embeddings (IsScalarTower.toAlgHom k A F) (IsScalarTower.toAlgHom k B G)
    (IsFractionRing.injective A F) (IsFractionRing.injective B G) ha hb).2

variable {X Y : Scheme.{u}}

omit [IsAlgClosed k] in
private theorem normal_left (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    (h : ∀ (U : X.affineOpens), Nonempty U.val →
      IsNormal (pullback (U.property.fromSpec ≫ f) g)) :
    IsNormal (pullback f g) := by
  refine (isNormal_iff_stalk_isNormalRing _).mpr fun z => ?_
  obtain ⟨U,hU,hz,_⟩ := exists_isAffineOpen_mem_and_subset
    (show pullback.fst f g z ∈ (⊤ : X.Opens) from trivial)
  have he := h ⟨U,hU⟩ ⟨⟨_,hz⟩⟩
  let i := pullback.snd hU.fromSpec (pullback.fst f g)
  have hi := isNormal_of_iso (pullbackRightPullbackFstIso f g hU.fromSpec)
  obtain ⟨a,ha⟩ := (show z ∈ Set.range i by
    rw [show i = _ from rfl, Scheme.Pullback.range_snd,hU.range_fromSpec]
    exact hz)
  rw [← ha]
  exact IsNormalRing.congr (asIso (i.stalkMap a)).commRingCatIsoToRingEquiv.symm
    ((isNormal_iff_stalk_isNormalRing _).mp hi a)

omit [IsAlgClosed k] in
private theorem chart (f : X ⟶ Spec (.of k)) (U : X.affineOpens) :
    letI : Algebra k Γ(X, U.val) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.val (by simp)).hom.toAlgebra
    Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U.val))) = U.property.fromSpec ≫ f := by
  change Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫
    f.appLE ⊤ U.val (by simp)) = U.property.fromSpec ≫ f
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) U.property (by simp),
    Spec.map_comp, IsAffineOpen.fromSpec_top]
  congr 1
  rw [← cancel_mono (Spec (.of k)).toSpecΓ]
  simp

private theorem normal_chart (f : X ⟶ Spec (.of k)) [IsNormal X] (U : X.affineOpens) :
    letI : Algebra k Γ(X, U.val) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.val (by simp)).hom.toAlgebra
    Algebra.IsGeometricallyNormal k Γ(X, U.val) := by
  have h := geometricallyNormal_tfae k X f
  dsimp only at h
  have h' := h.out 4 5
  refine h'.mp ?_ U
  intro L _ _ _ _
  have : Algebra.IsAlgebraic k L := Algebra.IsAlgebraic.of_finite k L
  have : IsIso (CommRingCat.ofHom (algebraMap k L)) :=
    (RingEquiv.ofBijective (algebraMap k L)
      ⟨FaithfulSMul.algebraMap_injective k L,
        IsPurelyInseparable.surjective_algebraMap_of_isSeparable k L⟩).toCommRingCatIso.isIso_hom
  exact isNormal_of_iso (asIso (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L)))))

set_option maxHeartbeats 900000 in
theorem normal_pullback (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [IsNormal X] [IsNormal Y] [IsIntegral X] [IsIntegral Y] :
    IsNormal (pullback f g) := by
  refine normal_left f g fun U hU => ?_
  suffices IsNormal (pullback g (U.property.fromSpec ≫ f)) from
    isNormal_of_iso (pullbackSymmetry _ _)
  refine normal_left g _ fun V hV => ?_
  letI : Algebra k Γ(X, U.val) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.val (by simp)).hom.toAlgebra
  letI : Algebra k Γ(Y, V.val) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appLE ⊤ V.val (by simp)).hom.toAlgebra
  have : IsNormal (Spec (.of (Γ(Y, V.val) ⊗[k] Γ(X, U.val)))) :=
    isNormal_spec_iff.mpr (tensor_normal k _ _ (normal_chart g V) (normal_chart f U))
  exact isNormal_of_iso ((pullback.congrHom (chart g V).symm (chart f U).symm).trans
    (pullbackSpecIso k Γ(Y, V.val) Γ(X, U.val)))

end BCHM.NR.Product
end
