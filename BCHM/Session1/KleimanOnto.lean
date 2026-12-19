module

public import StacksFrontier.AlgebraicGeometry.SectionPowerCohomology.CurveVanishing
public import StacksFrontier.AlgebraicGeometry.SectionPowerCohomology.PowerComposition
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.QuasicoherentIdeal
public import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Basic
import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic

/-! An affine nonvanishing locus and eventual surjectivity on H¹ imply
ampleness. For a fixed coherent ideal, kill a finite spanning set after
the threshold for surjectivity. The argument of Stacks 0B5X then works
in any dimension. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Stacks.SheafOfModules (nonvanishingOpen)
open Stacks.Cohomology.TwistedGradedModule (twist)
open Stacks.Cohomology.TwistedLocalizationMap (twistHom)
open Stacks.SheafOfModules.SectionPowerComposition (mul_comp assocHom)
universe u
namespace BCHM.Session1.Kleiman

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

set_option backward.isDefEq.respectTransparency false in
theorem onto_iso {A B : X.Modules} (e : A ≅ B) (n : ℕ) :
    Function.Surjective (cohomologyOverFieldMap k f e.hom n) := by
  intro y
  refine ⟨cohomologyOverFieldMap k f e.inv n y,?_⟩
  rw [← ConcreteCategory.comp_apply,← cohomologyOverFieldMap_comp,e.inv_hom_id,
    cohomologyOverFieldMap_apply,CategoryTheory.Functor.map_id]
  rfl

attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars
  Stacks.SheafOfModules.TensorSheafification.structureSheaf

variable (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [Stacks.SheafOfModules.IsInvertible X.presheaf
    (structureSheafRing X.toRingedSpace).property L]

attribute [local instance] Stacks.SheafOfModules.tensorRightEquiv

variable (s : L.sections)

/-- The threshold is expressed on isomorphic copies of the twists so
that different associations of tensor products can be used freely. -/
def OntoFrom (F : X.Modules) (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → ∀ G : X.Modules, (G ≅ twist X L F (n : ℤ)) →
    Function.Surjective (cohomologyOverFieldMap k f (twistHom X L s G 1) 1)

theorem onto_many (F : X.Modules) (N : ℕ) (hs : OntoFrom k f L s F N) (m : ℕ) (hm : 1 ≤ m) :
    Function.Surjective (cohomologyOverFieldMap k f
      (twistHom X L s (twist X L F (N : ℤ)) m) 1) := by
  induction m, hm using Nat.le_induction with
  | base => exact hs N le_rfl _ (Iso.refl _)
  | succ m _ ih =>
    let G := twist X L F (N : ℤ)
    have ht := hs (N+m) (Nat.le_add_right _ _) _
      (Stacks.SheafOfModules.twistedPowerAddIso X L F N m)
    have hu : Function.Surjective (cohomologyOverFieldMap k f (assocHom X L G m 1) 1) :=
      onto_iso k f (Stacks.SheafOfModules.twistedPowerAddIso X L G m 1) 1
    have he : twistHom X L s G m ≫ twistHom X L s (twist X L G (m : ℤ)) 1 ≫
        assocHom X L G m 1 = twistHom X L s G (m+1) := mul_comp X L s G m 1
    change Function.Surjective (cohomologyOverFieldMap k f (twistHom X L s G (m+1)) 1)
    rw [← he,cohomologyOverFieldMap_comp,cohomologyOverFieldMap_comp]
    exact hu.comp (ht.comp ih)

theorem vanish_after [IsProper f] [QuasiSeparatedSpace X]
    (hU : IsAffineOpen (nonvanishingOpen L s))
    (J : X.Modules) (hJ : _root_.SheafOfModules.IsCoherent J)
    (N : ℕ) (hs : OntoFrom k f L s J N) :
    ∃ n : ℕ, 1 ≤ n ∧ IsZero (cohomologyOverField k f (twist X L J (n : ℤ)) 1) := by
  classical
  let F := twist X L J (N : ℤ)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hinvPow : Stacks.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property
      (Stacks.SheafOfModules.TensorPower.tensorPower (Stacks.SheafOfModules.sectionSiteRing X)
        (Stacks.SheafOfModules.sectionSiteSheaf X) L (N : ℤ)) :=
    Stacks.SheafOfModules.TensorPower.isInvertible_tensorPower _ _ L (N : ℤ)
  have := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hinvPow
  have hF : _root_.SheafOfModules.IsCoherent F :=
    AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X J _
  have : F.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F).1
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : FiniteDimensional k (cohomologyOverField k f F 1) :=
    forall_finiteDimensional_cohomologyOverField_of_isProper k f F hF 1
  have kill (x : cohomologyOverField k f F 1) :
      ∃ m : ℕ, cohomologyOverFieldMap k f (twistHom X L s F m) 1 x = 0 := by
    obtain ⟨m,hm⟩ := Stacks.SheafOfModules.exists_mulPow_eq_zero_of_isAffineOpen_nonvanishingOpen
      X L s F hU 1 Nat.one_pos (cohomologyOverFieldAddEquivHgroup k f F 1 x)
    exact ⟨m,(cohomologyOverFieldMap_twistHom_eq_zero_iff k f L s F m x).mpr hm⟩
  obtain ⟨A,hA⟩ := (inferInstance : Module.Finite k (cohomologyOverField k f F 1 : Type u)).fg_top
  let m := max (A.sup fun x => (kill x).choose) 1
  have hm : 1 ≤ m := le_max_right _ _
  have hz : (⊤ : Submodule k (cohomologyOverField k f F 1 : Type u)) ≤
      LinearMap.ker (ModuleCat.Hom.hom (cohomologyOverFieldMap k f (twistHom X L s F m) 1)) := by
    rw [← hA]
    refine Submodule.span_le.mpr fun x hx => ?_
    exact cohomologyOverFieldMap_twistHom_eq_zero_of_le k f L s F
      (le_trans (Finset.le_sup (Finset.mem_coe.mp hx)) (le_max_left _ _)) x (kill x).choose_spec
  have hu := (onto_iso k f
    (Stacks.SheafOfModules.twistedPowerAddIso X L J N m) 1).comp
    (onto_many k f L s J N hs m hm)
  refine ⟨N+m,hm.trans (Nat.le_add_left _ _),ModuleCat.isZero_iff_subsingleton.mpr ⟨?_⟩⟩
  intro a b
  obtain ⟨x,rfl⟩ := hu a
  obtain ⟨y,rfl⟩ := hu b
  refine congrArg (fun x => cohomologyOverFieldMap k f
    (Stacks.SheafOfModules.twistedPowerAddIso X L J N m).hom 1 x) (show cohomologyOverFieldMap k f (twistHom X L s F m) 1 x =
      cohomologyOverFieldMap k f (twistHom X L s F m) 1 y from
    (show cohomologyOverFieldMap k f (twistHom X L s F m) 1 x = 0 from
      hz Submodule.mem_top).trans (show cohomologyOverFieldMap k f (twistHom X L s F m) 1 y = 0 from
      hz Submodule.mem_top).symm)

theorem ample_of_onto [IsProper f]
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (hU : IsAffineOpen (nonvanishingOpen L s))
    (hs : ∀ J : X.Modules, J.IsCoherent → ∃ N, OntoFrom k f L s J N) :
    Scheme.Modules.IsAmple X L := by
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have _ : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  refine Scheme.Modules.isAmple_of_forall_isZero_h1_quasicoherentIdeal L
    fun J ι hmono hJ => ?_
  have hJcoh : _root_.SheafOfModules.IsCoherent J :=
    @Stacks.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono X _
      (_root_.SheafOfModules.unit (structureSheafRing X.toRingedSpace)) J
      (Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X) hJ ι hmono
  obtain ⟨N, hN⟩ := hs J hJcoh
  obtain ⟨m,hm,hz⟩ := vanish_after k f L s hU J hJcoh N hN
  exact ⟨m,hm,ModuleCat.isZero_iff_subsingleton.mpr
    (@ModuleCat.subsingleton_of_isZero k _
      (cohomologyOverField k f (twist X L J (m : ℤ)) 1) hz)⟩

end BCHM.Session1.Kleiman
end
