module

public import BCHM.Session5.NullResolutionField
public import BCHM.Session5.TrivialClosed
public import BCHM.Session5.DesFibreTransport
import BCHM.Session4.DirSNC
import BCHM.Session5.DesGraph
import BCHM.Session5.MovGeneral
import BCHM.Session5.MovStrict
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! On a very general fibre, one point lies in all prescribed generic
open sets. The generic point of its normalization then does as well. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.NullResolution
open NR
variable {k : Type u} [Field k] {X Y T W U : Variety k}
attribute [local instance] Variety.scalars
variable {π : X.S ⟶ U.S} {G : ℕ → Polarized π}

lemma fibreProjective (c : Modification W X) {g : W.S ⟶ Y.S} {y : Y.S}
    (F : NormalizedFibre g y) : ProjectiveOver (F.a.f ≫ F.i ≫ c.f) := by
  have := F.closed
  exact ⟨IsProjectiveMorphism.comp F.a.projective.1
    (IsHProjective.comp_isClosedImmersion F.i c.projective.1),
    by rw [Category.assoc,Category.assoc,c.projective.2,F.overK,F.a.projective.2]⟩

lemma fibreVertical (Q : MapGraph π) (c : Modification W X) {g : W.S ⟶ Q.Y.S}
    (hc : Resolves Q c g) {y : Q.Y.S} (F : NormalizedFibre g y) (z t : F.F.S) :
    π ((F.a.f ≫ F.i ≫ c.f) z) = π ((F.a.f ≫ F.i ≫ c.f) t) := by
  have h (z : F.F.S) : π ((F.a.f ≫ F.i ≫ c.f) z) = Q.ρ y := by
    have hz : g (F.i (F.a.f z)) = y := F.image.le (Set.mem_range_self _)
    change (c.f ≫ π) (F.i (F.a.f z)) = _
    rw [← overBase Q c g hc,Scheme.Hom.comp_apply,hz]
  exact (h z).trans (h t).symm

lemma fibreDimension {g : W.S ⟶ Y.S} {y : Y.S} (F : NormalizedFibre g y) :
    topologicalKrullDim F.F.S = topologicalKrullDim (g ⁻¹' {y}) :=
  GeneralFibre.normDim g y F

lemma meetGeneric {g : W.S ⟶ Y.S} {x : W.S} (F : NormalizedFibre g (g x))
    (c : Modification W X) (O : X.S.Opens) (hx : c.f x ∈ O) :
    (F.a.f ≫ F.i ≫ c.f) (genericPoint F.F.S) ∈ O := by
  obtain ⟨z,hz⟩ := (normalizedFibreRange F).ge (show x ∈ g ⁻¹' {g x} from rfl)
  apply ((genericPoint_specializes z).map (F.a.f ≫ F.i ≫ c.f).continuous).mem_open O.isOpen
  change c.f ((F.a.f ≫ F.i) z) ∈ O
  rwa [hz]

lemma stalk (c : Modification W X) {g : W.S ⟶ Y.S} {y : Y.S}
    (F : NormalizedFibre g y) (hc : IsoAt c.f ((F.a.f ≫ F.i ≫ c.f) (genericPoint F.F.S))) :
    Function.Surjective ((F.a.f ≫ F.i ≫ c.f).stalkMap (genericPoint F.F.S)) := by
  let z := genericPoint F.F.S
  let w := F.i (F.a.f z)
  have hw := Directed.iso_stalk c w hc
  have := F.closed
  have := F.a.birational.isIso_stalkMap z
    (by rw [genericPoints_eq_singleton];exact rfl)
  rw [Scheme.Hom.stalkMap_comp,Scheme.Hom.stalkMap_comp]
  exact (ConcreteCategory.bijective_of_isIso (F.a.f.stalkMap z)).2.comp
    ((F.i.stalkMap_surjective _).comp (ConcreteCategory.bijective_of_isIso (c.f.stalkMap w)).2)

variable [IsAlgClosed k] [Uncountable k]

theorem fibres (hw : IsNormal W.S) (c : Modification W X) (g : W.S ⟶ Y.S)
    (hg : Contraction g) (O : ℕ → X.S.Opens) (ho : ∀ i, genericPoint X.S ∈ O i) :
    VeryGeneral Y fun y => ∃ F : NormalizedFibre g y,
      topologicalKrullDim F.F.S =
        (((topologicalKrullDim X.S).unbotD 0).toNat - ((topologicalKrullDim Y.S).unbotD 0).toNat : ℕ) ∧
      ∀ i, (F.a.f ≫ F.i ≫ c.f) (genericPoint F.F.S) ∈ O i := by
  have hv : VeryGeneral X fun x => ∀ i, x ∈ O i := by
    refine ⟨fun i => (O i : Set X.S)ᶜ,fun i => ⟨(O i).isOpen.isClosed_compl,?_⟩,
      fun x _ h i => not_not.mp (h i)⟩
    exact fun e => e.ge (Set.mem_univ _) (ho i)
  have hh := (genericFibreDimension g hg hw).inter
    (hv.pull c.f c.projective.2 (Resolution.surjective c).denseRange)
  refine (hh.push g hg.1.2 hg.2.2.1.denseRange).imp ?_
  rintro _ ⟨x,hx,rfl,⟨hi,hd⟩,ho'⟩
  obtain ⟨F⟩ := normalizedFibreOfIrreducible g hg.1 _ (NR.closedImage g hg.1.2 x hx) hi
  rw [modelDimension c] at hd
  exact ⟨F,(fibreDimension F).trans hd,fun i => meetGeneric F c _ (ho' i)⟩

lemma positive (hπ : ProjectiveOver π) (h : NullFamily G) (Q : MapGraph π)
    (e : Q.Y.F →ₐ[k] X.F) (hl : ChainField G e.fieldRange) {F : Variety k}
    (hd : topologicalKrullDim F.S =
      (((topologicalKrullDim X.S).unbotD 0).toNat -
        ((topologicalKrullDim Q.Y.S).unbotD 0).toNat : ℕ)) :
    ∃ n : ℕ, topologicalKrullDim F.S = ↑(n+1 : ℕ) := by
  have he := hl.dimension hπ h e rfl
  have hx := dimensionNat X
  have hy := dimensionNat Q.Y
  generalize ((topologicalKrullDim X.S).unbotD 0).toNat = m at hx hd
  generalize ((topologicalKrullDim Q.Y.S).unbotD 0).toNat = r at hy hd
  rw [hx,hy] at he
  have hr : r < m := by exact_mod_cast he
  exact ⟨m-r-1,by rw [hd,show m-r-1+1 = m-r by omega]⟩

end BCHM.NV.NullResolution
end
