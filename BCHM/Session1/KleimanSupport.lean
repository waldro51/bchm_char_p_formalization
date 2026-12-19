module

public import BCHM.Session1.KleimanOnto
public import BCHM.Session1.KleimanSmaller
public import StacksFrontier.AlgebraicGeometry.AmpleFiniteSurjective.Basic
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
import StacksFrontier.AlgebraicGeometry.ProperAmpleCohomology.Basic
import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic
import StacksFrontier.AlgebraicGeometry.Meromorphic.DenominatorSupport
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafTensorAdditiveOnOpens

/-! The only sheaves for which we need induction are supported off the
nonvanishing open. Give the support its annihilator scheme structure, so
that even the possible nilpotent structure is included. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Stacks.HighTwistVanishing Stacks.AlgebraicGeometry.CoherentTFAE
open Stacks.Cohomology.TwistedLocalizationMap (twistHom bijective_twistHom_app)
open Stacks.SheafOfModules (nonvanishingOpen)
open scoped Stacks.Topology.SheafTensorAdditiveOnOpens

universe u
namespace BCHM.Session1.Kleiman
variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]

section Support

variable (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

include f in
theorem supported_vanishing (h : OnSmaller L)
    (F : X.Modules) [F.IsCoherent] (hF : _root_.SheafOfModules.supp F ≠ Set.univ) :
    HasHighTwistVanishing L F := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let i := (annihilatorIdeal F).subschemeι
  have hr : Set.range i.base ≠ Set.univ := by
    rwa [supp_eq_support_annihilatorIdeal F, ← (annihilatorIdeal F).range_subschemeι] at hF
  obtain ⟨G,hG,⟨e⟩⟩ := exists_isCoherent_pushforward_iso_subschemeι_annihilatorIdeal F
  have : G.IsQuasicoherent := (isQuasicoherent_isFiniteType_of_isCoherent G).1
  have : Stacks.Ample.IsInvertibleModule (annihilatorIdeal F).subscheme ((Scheme.Modules.pullback i).obj L) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback i L
  have ha := h _ i hr
  exact of_iso e (Stacks.AmpleFiniteSurjective.hasHighTwistVanishing_pushforward i L G
    (Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist
      (i ≫ f) G _ ha))

end Support

attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars
  Stacks.SheafOfModules.TensorSheafification.structureSheaf

set_option backward.isDefEq.respectTransparency false in
/-- A map injective on all sections over subopens of U has its
kernel supported on the complement of U. We allow a monic second
factor to handle the epimorphism onto the image in the same step. -/
theorem supp_kernel {A B C : X.Modules} (φ : A ⟶ B) (ψ : B ⟶ C)
    (U : X.Opens)
    (h : ∀ V : X.Opens, V ≤ U → Function.Injective ((φ ≫ ψ).val.app (op V))) :
    _root_.SheafOfModules.supp (kernel φ) ⊆ (↑U : Set X)ᶜ := by
  intro x hx hxU
  change x ∈ (⟨(kernel φ).val,(kernel φ).isSheaf⟩ :
    RingedSpace.ModuleSheaf.{u} X.toRingedSpace).supp at hx
  rw [RingedSpace.ModuleSheaf.mem_supp_iff] at hx
  obtain ⟨W,t,hxW,hne⟩ := hx
  let V := W ⊓ U
  have hv : V ≤ W := inf_le_left
  have he : ∀ v : (kernel φ).val.obj (op V), v = 0 := by
    intro v
    have hmono : Mono (kernel.ι φ) := inferInstance
    have : Mono (kernel.ι φ).val :=
      (_root_.SheafOfModules.forget _).map_mono (kernel.ι φ)
    apply PresheafOfModules.injective_of_mono (kernel.ι φ).val (op V)
    apply h V inf_le_right
    have hc : kernel.ι φ ≫ φ ≫ ψ = 0 := by rw [← Category.assoc,kernel.condition,zero_comp]
    exact (congrArg (fun m : kernel φ ⟶ C => m.val.app (op V) v) hc).trans
      ((congrArg (fun m : kernel φ ⟶ C => m.val.app (op V) 0) hc).symm)
  refine hne ((sectionGerm_val_map X (kernel φ) hv x ⟨hxW,hxU⟩ t).symm.trans ?_)
  exact (congrArg (fun z => (⟨(kernel φ).val,(kernel φ).isSheaf⟩ :
    RingedSpace.ModuleSheaf.{u} X.toRingedSpace).sectionGerm V x ⟨hxW,hxU⟩ z)
    (he ((kernel φ).val.map (homOfLE hv).op t))).trans (map_zero _)

variable (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

abbrev tensorBy (P : X.Modules) : X.Modules ⥤ X.Modules :=
  (Stacks.SheafOfModules.Tensor.sheafTensor.{u,u,u,u,u} X.sheaf).flip.obj P

include f in
/-- Only the kernel in degree two and the cokernel in degree one
occur in the long exact sequences for the image factorization. -/
theorem onto_tensor {A B : X.Modules} (φ : A ⟶ B)
    (hk : HasHighTwistVanishing L (kernel (Abelian.factorThruImage φ)))
    (hc : HasHighTwistVanishing L (cokernel φ)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Function.Surjective (cohomologyOverFieldMap k f
      ((tensorBy (X := X) (Stacks.Ample.tensorPowModule X L (n : ℤ))).map φ) 1) := by
  obtain ⟨a,ha⟩ := hk
  obtain ⟨b,hb⟩ := hc
  refine ⟨max a b,fun n hn => ?_⟩
  let P := Stacks.Ample.tensorPowModule X L (n : ℤ)
  let T := tensorBy (X := X) P
  have hS : ∀ {M N : X.Modules} (g : M ⟶ N) [Epi g], (ShortComplex.kernelSequence g).ShortExact :=
    fun g => .mk' (ShortComplex.kernelSequence_exact g) inferInstance (inferInstanceAs (Epi g))
  have h₁ := Stacks.AmpleCohomologicalCriterion.shortExact_map_tensorRight X P
    (hS (Abelian.factorThruImage φ))
  have h₂ := Stacks.AmpleCohomologicalCriterion.shortExact_map_tensorRight X P (hS (cokernel.π φ))
  obtain ⟨d₁,-,-,hd₁,-⟩ := exists_cohomologyOverField_longExactSequence k f h₁
  obtain ⟨d₂,-,hd₂,-,-⟩ := exists_cohomologyOverField_longExactSequence k f h₂
  have hu : Function.Surjective (cohomologyOverFieldMap k f
      (T.map (Abelian.factorThruImage φ)) 1) := by
    have hzero := ModuleCat.subsingleton_of_isZero
      ((isZero_cohomologyOverField_iff_isZero_hgroup k f
        (T.obj (kernel (Abelian.factorThruImage φ))) 2).mpr
        (ha n 2 (le_trans (le_max_left _ _) hn) (by decide)))
    exact fun y => (hd₁ 1 y).1 (hzero.elim _ _)
  have hv : Function.Surjective (cohomologyOverFieldMap k f (T.map (Abelian.image.ι φ)) 1) := by
    have hzero := ModuleCat.subsingleton_of_isZero
      ((isZero_cohomologyOverField_iff_isZero_hgroup k f
        (T.obj (cokernel φ)) 1).mpr (hb n 1 (le_trans (le_max_right _ _) hn) Nat.one_pos))
    exact fun y => (hd₂ 1 y).1 (hzero.elim _ _)
  have he : T.map φ = T.map (Abelian.factorThruImage φ) ≫ T.map (Abelian.image.ι φ) := by
    rw [← T.map_comp,Abelian.image.fac]
  change Function.Surjective (cohomologyOverFieldMap k f (T.map φ) 1)
  rw [he,cohomologyOverFieldMap_comp]
  exact hv.comp hu

end BCHM.Session1.Kleiman
end
