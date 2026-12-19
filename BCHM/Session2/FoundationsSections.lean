module

public import BCHM.Basic
public import Mathlib.Algebra.Module.Submodule.Union
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeRegular
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionAssociatedPoints
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Finite
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
public import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
public import StacksFrontier.AlgebraicGeometry.HProjective.AffineBase
public import StacksFrontier.AlgebraicGeometry.HProjective.QuasiProjectiveOfHQuasiProjective
public import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleLocalGeneration.FromExtension
public import StacksFrontier.AlgebraicGeometry.AmpleEventualGeneration.Affine
public import StacksFrontier.AlgebraicGeometry.AmpleGlobalGeneration.Twist

/-!
# Simultaneous cuts of two scheme fibres

Twist by a sufficiently positive power of an ample invertible module so that
both the twist and the twisted line bundle are globally generated. Each
associated point on either fibre excludes one proper vector subspace of
sections. This includes the embedded points of a nonreduced fibre.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Ample Stacks.RelativeVeryAmple Stacks.HProjective
open Stacks.AmpleEventualGeneration Stacks.StalkwiseGeneration
open scoped Classical Stacks.ModuleStalk
universe u
namespace BCHM.Foundations.FlatFamily

def hasCut {X Y Z : Scheme.{u}} (i : Y ⟶ X) (j : Z ⟶ X) (L : X.Modules) : Prop :=
  ∃ h : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L,
  ∃ s : Γ(L, ⊤), s ≠ 0 ∧
    Stacks.Divisors.IsEffectiveCartierDivisor ((@zeroScheme X L h s).comap i) ∧
    Stacks.Divisors.IsEffectiveCartierDivisor ((@zeroScheme X L h s).comap j)

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}

private theorem assFinite (X : Scheme.{u}) [IsNoetherian X] :
    (Stacks.Divisors.schemeAssociatedPoints X).Finite := by
  have : (Stacks.Divisors.structureModule X).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X
  rw [Stacks.Divisors.schemeAssociatedPoints_eq]
  simpa using associatedPoints_inter_finite (Stacks.Divisors.structureModule X) ⊤
    (by simpa using isCompact_univ (X := ↥X))

private theorem goodPull [IsNoetherian Y] (i : Y ⟶ X)
    (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) (h : ∀ y ∈ Stacks.Divisors.schemeAssociatedPoints Y, i y ∈ nonvanishingLocus L s) :
    Stacks.Divisors.IsEffectiveCartierDivisor ((zeroScheme X L s).comap i) := by
  let M := (Scheme.Modules.pullback i).obj L
  let t := pullbackGlobalSections i L s
  have h' : ∀ y ∈ Stacks.Divisors.schemeAssociatedPoints Y, y ∈ nonvanishingLocus M t := by
    intro y hy
    rw [← Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections]
    exact h y hy
  rw [← Stacks.Divisors.zeroScheme_pullback]
  have ht : (Stacks.Divisors.sectionsOfTop M t).eval (op ⊤) = t :=
    Stacks.Divisors.sectionsOfTop_eval_top M t
  change Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme Y M t)
  rw [← ht,isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection,
    Stacks.Divisors.isRegularSection_iff_forall_associatedPoint_notMem_maximalSmul,ht]
  exact h'

private def vanishAt (L : X.Modules) (x : X) : Submodule Γ(X, ⊤) Γ(L, ⊤) where
  carrier := {s | (L.presheaf.Γgerm x).hom s ∈ Stacks.ModuleStalk.maximalSmul L x}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq,map_add]
    exact add_mem ha hb
  smul_mem' c s hs := by
    rw [Set.mem_ofPred_eq,Stacks.ModuleStalk.Γgerm_smul]
    exact Submodule.smul_mem _ _ hs

private theorem nonzeroSection (L : X.Modules) [IsInvertibleModule X L] (hg : IsFinGen L)
    (x : X) : ∃ s : Γ(L, ⊤), x ∈ nonvanishingLocus L s := by
  obtain ⟨I,t,_,h⟩ := Stacks.AmpleLocalGeneration.isFinGenOn_of_isFinGen hg ⊤
  obtain ⟨a,ha⟩ := exists_mem_nvOpen_of_span_eq_top L t x (h x (Opens.mem_top x))
  exact ⟨t a, ha⟩

private theorem avoid [Infinite k] (p : X ⟶ Spec (.of k))
    (L : X.Modules) [IsInvertibleModule X L] (hg : IsFinGen L)
    {S : Set X} (hS : S.Finite) : ∃ s : Γ(L, ⊤), S ⊆ nonvanishingLocus L s := by
  let : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom.toAlgebra
  let : Module k Γ(L, ⊤) := Module.compHom _ (algebraMap k Γ(X, ⊤))
  have : IsScalarTower k Γ(X, ⊤) Γ(L, ⊤) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Finite S := hS
  let V (x : S) : Submodule k Γ(L, ⊤) := (vanishAt L x.val).restrictScalars k
  have hV (x : S) : V x ≠ ⊤ := by
    intro e
    obtain ⟨s,hs⟩ := nonzeroSection L hg x.val
    exact hs (show s ∈ V x by rw [e]; trivial)
  obtain ⟨s,hs⟩ := Submodule.exists_forall_notMem_of_forall_ne_top V hV
  exact ⟨s,fun x hx => hs ⟨x,hx⟩⟩

private theorem cut [IsAlgClosed k] (X : Variety k)
    [IsNoetherian Y] [IsNoetherian Z] (i : Y ⟶ X.S) (j : Z ⟶ X.S)
    (L : X.S.Modules) [IsInvertibleModule X.S L] (hg : IsFinGen L) : hasCut i j L := by
  let I := i '' Stacks.Divisors.schemeAssociatedPoints Y
  let J := j '' Stacks.Divisors.schemeAssociatedPoints Z
  let η := genericPoint X.S
  have hS : (insert η (I ∪ J)).Finite :=
    (((assFinite Y).image i).union ((assFinite Z).image j)).insert _
  obtain ⟨s,hs⟩ := avoid X.toSpec L hg hS
  have hi : AlgebraicGeometry.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp (inferInstanceAs (IsInvertibleModule X.S L))
  refine ⟨hi,s,?_,goodPull i L s ?_,goodPull j L s ?_⟩
  · intro e
    have := hs (Set.mem_insert η (I ∪ J))
    rw [e,nonvanishingLocus_zero] at this
    exact this
  · exact fun y hy => hs (.inr (.inl ⟨y,hy,rfl⟩))
  · exact fun z hz => hs (.inr (.inr ⟨z,hz,rfl⟩))

theorem move [IsAlgClosed k] (X : Variety k) {Y Z : Scheme.{u}}
    [IsNoetherian Y] [IsNoetherian Z] (i : Y ⟶ X.S) (j : Z ⟶ X.S)
    (L : X.S.Modules) [hL : IsInvertibleModule X.S L] :
    ∃ M : X.S.Modules, IsInvertibleModule X.S M ∧ hasCut i j M ∧ hasCut i j (tensorModules X.S L M) := by
  obtain ⟨_,A,ha,hA⟩ := isQuasiProjective_of_isHQuasiProjective X.toSpec X.quasiProjective
  have h := isAmple_of_isRelativelyAmple_of_isAffine X.toSpec A hA
  obtain ⟨a,ha'⟩ := Stacks.AmpleLocalGeneration.isEventuallyFinGenPowers_of_isAmple A h
  obtain ⟨b,hb'⟩ := Stacks.AmpleLocalGeneration.isEventuallyGloballyGenerated_of_isAmple A h L
    (Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L)
    (isFiniteType_of_isInvertibleModule L)
  let M := tensorPowModule X.S A (max a b)
  have hM : IsInvertibleModule X.S M := inferInstance
  have ht : IsInvertibleModule X.S (tensorModules X.S L M) :=
    @Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ _ X.S.presheaf
      X.S.ringCatSheaf.property _ _ _ _ hL hM
  exact ⟨M,hM,cut X i j M (ha' _ (le_max_left a b)),
    cut X i j (tensorModules X.S L M) (IsFinGen.of_iso (hb' _ (le_max_right a b))
      (AlgebraicGeometry.SheafOfModules.tensorIso X.S.presheaf
        (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X.S) L M))⟩

end BCHM.Foundations.FlatFamily
end
