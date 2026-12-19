module

public import BCHM.Session2.KeelerTwist
import StacksFrontier.AlgebraicGeometry.CoherentDevissage.IntegralGenericWitness
import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Basic
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
import StacksFrontier.AlgebraicGeometry.PushforwardCoherent
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.LocallyNoetherian
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness
import Mathlib.AlgebraicGeometry.FunctionField

/-! A nonzero ideal on an integral closed subscheme has generic rank
one. Frobenius does not move the support. Apply the twisted comparison
of coherent modules at the generic point of that subscheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.Ample Stacks.RelativeVeryAmple Stacks.Frobenius Stacks.Algebraization
open Stacks.ModuleStalkSpecialization
open Stacks.AlgebraicGeometry.HigherRankIrreducibleDevissage
open scoped Classical TensorProduct
universe u
namespace BCHM.Comparison.Keeler

attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor
attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.Hom

variable {X Z : Scheme.{u}}

theorem genericUnit (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z] :
    let z := genericPoint Z
    let M := (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)
    letI := stalkModule M (i z)
    IsSimpleModule (X.presheaf.stalk (i z)) (M.presheaf.stalk (i z)) := by
  intro z M
  letI := stalkModule M (i z)
  have hi : Topology.IsInducing (ConcreteCategory.hom i.base) :=
    (IsClosedImmersion.isClosedEmbedding i).isInducing
  letI : Module (X.presheaf.stalk (i z)) (Z.presheaf.stalk z) :=
    Module.compHom _ (i.stalkMap z).hom
  have : IsSimpleModule (Z.presheaf.stalk z) (Z.presheaf.stalk z) :=
    (inferInstance : IsSimpleModule Z.functionField Z.functionField)
  have : RingHomSurjective (i.stalkMap z).hom := ⟨i.stalkMap_surjective z⟩
  have : IsSimpleModule (X.presheaf.stalk (i z)) (Z.presheaf.stalk z) :=
    (LinearMap.isSimpleModule_iff_of_bijective
      (σ := (i.stalkMap z).hom)
      (l := { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
      Function.bijective_id).mpr inferInstance
  apply Module.length_eq_one_iff.mp
  exact (Stacks.Chow.length_stalk_pushforwardStructureSheaf i z hi).trans
    (Module.length_eq_one _ _)

theorem genericIdeal (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
    (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule)
    (hne : ¬ IsZero ((Scheme.Modules.pushforward i).obj I.toSheafOfModules)) :
    let M := (Scheme.Modules.pushforward i).obj I.toSheafOfModules
    i (genericPoint Z) ∈ SheafOfModules.supp M := by
  apply (Stacks.AlgebraicGeometry.HigherRankIrreducibleDevissage.mem_supp_pushforward_iff i I.toSheafOfModules _).mpr
  obtain ⟨U,t,ht⟩ : ∃ (U : Z.Opens) (t : Γ(I.toSheafOfModules,U)),
      (t.val : Γ(Z,U)) ≠ 0 := by
    by_contra! h
    apply hne
    apply (IsZero.iff_id_eq_zero _).mpr
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.Hom.ext
    funext U
    apply ModuleCat.Hom.ext
    ext t
    exact Subtype.ext (h (i ⁻¹ᵁ U.unop) t)
  let s : Γ(Z,U) := t.val
  have hV : (Z.basicOpen s : Set Z).Nonempty :=
    (Z.basicOpen s).ne_bot_iff_nonempty.mp (fun h => ht ((basicOpen_eq_bot_iff s).mp h))
  have hξ : genericPoint Z ∈ Z.basicOpen s :=
    ((genericPoint_spec Z).mem_open_set_iff (Z.basicOpen s).isOpen).mpr (by simpa using hV)
  have hx := Z.basicOpen_le s hξ
  let A : Z.Modules := I.toSheafOfModules
  refine ⟨A.presheaf.germ U (genericPoint Z) hx t,fun h => ?_⟩
  obtain ⟨W,hw,j,_,he⟩ := A.presheaf.germ_eq (genericPoint Z) hx hx t 0
    (h.trans (map_zero _).symm)
  rw [map_zero] at he
  have hs : (Z.presheaf.map j.op) s = 0 :=
    congrArg (fun y : Γ(A,W) => (y.val : Γ(Z,W))) he
  have hu := (Z.mem_basicOpen s _ hx).mp hξ
  rw [← Z.presheaf.germ_res_apply j _ hw s,hs,map_zero] at hu
  exact not_isUnit_zero hu

theorem genericSimple (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
    (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule)
    (hne : ¬ IsZero ((Scheme.Modules.pushforward i).obj I.toSheafOfModules)) :
    let x := i (genericPoint Z)
    let M := (Scheme.Modules.pushforward i).obj I.toSheafOfModules
    letI := stalkModule M x
    IsSimpleModule (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  intro x M
  let N := (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)
  letI := stalkModule M x
  letI := stalkModule N x
  let g : M ⟶ N := (Scheme.Modules.pushforward i).map I.ι
  have : Mono I.ι := SheafOfModules.Submodule.instMonoι I
  have hm : Mono g := by unfold g; infer_instance
  let l := stalkMapLinear (X := X.toTopCat) (R := X.presheaf) M.val N.val g.val x
  have hi : Function.Injective l :=
    (AlgebraicGeometry.SheafOfModules.mono_iff_injective_stalkMap g).mp hm x
  have h : IsSimpleModule (X.presheaf.stalk x) (N.presheaf.stalk x) := genericUnit i
  have : Nontrivial (M.presheaf.stalk x) :=
    (SheafOfModules.mem_supp_iff_nontrivial_stalk M x).mp (genericIdeal i I hne)
  have hn : l ≠ 0 := fun he => by
    obtain ⟨a,b,hab⟩ := exists_pair_ne (M.presheaf.stalk x)
    exact hab (hi (by rw [he]; rfl))
  exact (LinearMap.isSimpleModule_iff_of_bijective l
    ⟨hi,@LinearMap.surjective_of_ne_zero _ _ _ _ _ _ _ _ h l hn⟩).mpr h

theorem generic [IsNoetherian X] (p : ℕ) [Fact p.Prime]
    (hc : IsInCharacteristic X p) [AlgebraicGeometry.IsFinite (absoluteFrobenius X p hc)]
    (L : X.Modules) [IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)
    (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
    (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule)
    (hI : I.toSheafOfModules.IsQuasicoherent) :
    let M := (Scheme.Modules.pushforward i).obj I.toSheafOfModules
    IsZero M ∨ ∃ (a : ℕ) (f : (Scheme.Modules.pushforward (absoluteFrobenius X p hc)).obj M ⟶
      tensorModules X M (tensorPowModule X L (a:ℤ))),
      (p-1) ∣ a ∧ SheafOfModules.supp (cokernel f) ⊂ SheafOfModules.supp M := by
  intro M
  by_cases hz : IsZero M
  · exact Or.inl hz
  right
  let F := absoluteFrobenius X p hc
  let P := (Scheme.Modules.pushforward F).obj M
  let x := i (genericPoint Z)
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  have : (SheafOfModules.unit Z.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent Z
  have : Mono I.ι := SheafOfModules.Submodule.instMonoι I
  have : I.toSheafOfModules.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono I.ι
  have : M.IsCoherent :=
    Stacks.AlgebraicGeometry.PushforwardCoherent.pushforward_isCoherent_of_isFinite i _
  have : P.IsCoherent :=
    Stacks.AlgebraicGeometry.PushforwardCoherent.pushforward_isCoherent_of_isFinite F _
  have hp : x ∈ SheafOfModules.supp P := by
    let g := TopCat.Presheaf.stalkPushforward Ab.{u} F.base M.presheaf x
    have h : Topology.IsInducing F.base := Topology.IsInducing.id
    have : IsIso g := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
      (C := Ab.{u}) h M.presheaf x
    obtain ⟨s,hs⟩ := genericIdeal i I hz
    obtain ⟨t,ht⟩ := (AddCommGrpCat.epi_iff_surjective g).mp inferInstance s
    refine ⟨t,fun h => hs ?_⟩
    rw [← ht, h]
    exact map_zero g.hom
  exact twistedMap L hL P M x hp (genericSimple i I hz) _ (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)

end BCHM.Comparison.Keeler
end
