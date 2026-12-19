module

public import BCHM.Session5.ChainPath
public import BCHM.Session5.MovRealization
public import BCHM.Session5.MovContractions
public import BCHM.Session5.MovField
public import BCHM.Applications
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The field of the incidence quotient is relatively algebraically
closed. On any resolving model the finite part of Stein factorization
is therefore birational, even when the quotient graph itself was not
assumed to be a Stein factorization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.NullResolution
open NR
variable {k : Type u} [Field k] {X Y T W U : Variety k}
attribute [local instance] Variety.scalars
variable {π : X.S ⟶ U.S} {G : ℕ → Polarized π}

lemma overBase (Q : MapGraph π) (c : Modification W X) (g : W.S ⟶ Q.Y.S)
    (hc : Resolves Q c g) : g ≫ Q.ρ = c.f ≫ π := by
  obtain ⟨R,b,d,hb,hd⟩ := hc
  have : Surjective b.f := ⟨Resolution.surjective b⟩
  have : U.S.IsSeparated := by
    have := U.quasiProjective.isSeparated
    rw [Scheme.isSeparated_iff,← CategoryTheory.Limits.terminal.comp_from U.toSpec]
    infer_instance
  apply ext_of_isDominant b.f
  rw [← Category.assoc,hd,Category.assoc,Q.compatible,← Category.assoc,← hb,Category.assoc]

lemma projective (hπ : ProjectiveOver π) (Q : MapGraph π) (c : Modification W X)
    (g : W.S ⟶ Q.Y.S) (hc : Resolves Q c g) : ProjectiveOver g := by
  have he := overBase Q c g hc
  have := Q.projective.1.isSeparated
  refine ⟨IsProjectiveMorphism.of_comp _ Q.ρ ?_,?_⟩
  · rw [he]
    exact IsProjectiveMorphism.comp c.projective.1 hπ.1
  rw [← Q.projective.2,← Category.assoc,he,Category.assoc,hπ.2,c.projective.2]

private lemma finiteGeneric {T Y : Scheme.{u}} (d : T ⟶ Y) [AlgebraicGeometry.IsFinite d]
    {t : T} {y : Y} (h : d t = y) :
    ∃ r : Y.presheaf.stalk y →+* T.presheaf.stalk t, r.QuasiFinite ∧
      T.fromSpecStalk t ≫ d = Spec.map (CommRingCat.ofHom r) ≫ Y.fromSpecStalk y := by
  subst y
  exact ⟨(d.stalkMap t).hom,d.quasiFiniteAt t,(Scheme.SpecMap_stalkMap_fromSpecStalk d).symm⟩

lemma finiteSurj (e : Y.F →ₐ[k] X.F) (hl : ChainField G e.fieldRange)
    (j : T.F →ₐ[k] X.F) (r : Y.F →ₐ[k] T.F) (hr : r.toRingHom.QuasiFinite)
    (he : j.comp r = e) : Function.Surjective r := by
  let := r.toRingHom.toAlgebra
  have : Algebra.QuasiFinite Y.F T.F := hr
  have : Module.Finite Y.F T.F := Module.Finite.of_quasiFinite
  intro t
  have ht : IsAlgebraic e.fieldRange (j t) := by
    let p := e.equivFieldRange.toAlgHom.toRingHom
    exact (Algebra.IsAlgebraic.isAlgebraic (R := Y.F) t).ringHom_of_comp_eq p j.toRingHom
      p.injective (by ext x;exact DFunLike.congr_fun he.symm x)
  obtain ⟨u,hu⟩ := hl.algebraic_mem _ ht
  exact ⟨u,j.injective ((DFunLike.congr_fun he _).trans hu)⟩

theorem stein (g : W.S ⟶ Y.S) (hg : ProjectiveOver g) (hw : IsNormal W.S) (hy : IsNormal Y.S)
    (c : Modification W X) (e : Y.F →ₐ[k] X.F) (hl : ChainField G e.fieldRange)
    (he : FieldMap g ((Links.pull c).toAlgHom.comp e)) : Contraction g := by
  obtain ⟨T,b,d,hb,hd,hfin,hbd⟩ := Applications.projectiveStein g hg hw
  obtain ⟨i,hi⟩ := genericFieldMap hb.1.2 hb.2.2.1.denseRange
  have hη : d (genericPoint T.S) = genericPoint Y.S := by
    rw [← hi.generic,← Scheme.Hom.comp_apply,hbd,he.generic]
  obtain ⟨r,hr,h⟩ := finiteGeneric d hη
  let u : Y.F →ₐ[k] T.F := { toRingHom := r, commutes' := fieldCompatibility hd.2 h }
  have hu : FieldMap d u := h
  have h' := hu.comp hi
  rw [hbd] at h'
  have eq := h'.unique he
  have surj := finiteSurj e hl ((Links.pull c).symm.toAlgHom.comp i) u hr (by
    ext z
    exact (congrArg (Links.pull c).symm (DFunLike.congr_fun eq z)).trans ((Links.pull c).symm_apply_apply _))
  let a : Modification T Y := {
    f := d
    projective := hd
    pull := RingEquiv.ofBijective u.toRingHom ⟨u.injective,surj⟩
    generic := h }
  rw [← hbd]
  exact contractionComp hb (contractionOfModification a hy)

theorem contraction (hπ : ProjectiveOver π) (Q : MapGraph π) (e : Q.Y.F →ₐ[k] X.F)
    (a : X.F →ₐ[k] Q.W.F) (ha : FieldMap Q.a.f a) (hb : FieldMap Q.b (a.comp e))
    (hl : ChainField G e.fieldRange) (c : Modification W X) (g : W.S ⟶ Q.Y.S)
    (hw : IsNormal W.S) (hc : Resolves Q c g) : Contraction g :=
  stein g (projective hπ Q c g hc) hw Q.normalY c e hl (Links.resolve (Q := Q) e a ha hb c g hc)

end BCHM.NV.NullResolution
end
