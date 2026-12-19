module

public import BCHM.Types.Comparison
public import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
import StacksFrontier.AlgebraicGeometry.Morphisms.GraphClosure
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.RingTheory.Filtration

/-! A criterion for an affine chart of a projective scheme to be
projective over a new base. A pole detectable in every power, up to
one fixed cost, excludes a point of the graph at infinity by Krull
intersection. This argument works on the graph before normalization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
  Stacks.Chow Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Boundary
variable {X Z Y S : Scheme.{u}}

theorem top (q : Z ⟶ Y) [AlgebraicGeometry.IsIntegral Z] (a : Γ(Y,⊤)) (z : Z) :
    Z.germToFunctionField ⊤ (q.appTop a) =
      algebraMap (Z.presheaf.stalk z) Z.functionField
        ((q.stalkMap z).hom (Y.presheaf.germ ⊤ (q z) trivial a)) := by
  rw [← Z.algebraMap_germ_eq_germToFunctionField (x := z) (U := ⊤) trivial]
  exact congrArg (algebraMap _ Z.functionField) (q.germ_stalkMap_apply ⊤ z trivial a).symm

theorem topComp {T : Scheme.{u}} [AlgebraicGeometry.IsIntegral Z]
    [AlgebraicGeometry.IsIntegral T] (j : T ⟶ Z) [IsDominant j] (q : Z ⟶ Y) (a : Γ(Y,⊤)) :
    dominantFunctionFieldMap j (Z.germToFunctionField ⊤ (q.appTop a)) =
      T.germToFunctionField ⊤ ((j ≫ q).appTop a) := by
  obtain ⟨t⟩ := (show Nonempty T from inferInstance)
  rw [top q a (j t),dominantFunctionFieldMap_algebraMap j t,top (j ≫ q) a t,
    Scheme.Hom.stalkMap_comp]
  rfl

theorem intersection (Z : Scheme.{u}) [AlgebraicGeometry.IsIntegral Z]
    [IsLocallyNoetherian Z] (z : Z) (r : Z.presheaf.stalk z)
    (hr : r ∈ IsLocalRing.maximalIdeal _) (b : Z.functionField)
    (h : ∀ n : ℕ, ∃ a : Z.presheaf.stalk z,
      algebraMap _ Z.functionField (a*r^n) = b) : b = 0 := by
  obtain ⟨a,ha⟩ := h 0
  rw [pow_zero,mul_one] at ha
  have he : a ∈ ⨅ n : ℕ, (IsLocalRing.maximalIdeal (Z.presheaf.stalk z)) ^ n := by
    apply Ideal.mem_iInf.mpr
    intro n
    obtain ⟨u,hu⟩ := h n
    rw [IsFractionRing.injective _ Z.functionField (ha.trans hu.symm)]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hr n)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.IsPrime.ne_top inferInstance)] at he
  rw [← ha,show a = 0 from he,map_zero]

variable [AlgebraicGeometry.IsIntegral X] {U : X.Opens}
    [AlgebraicGeometry.IsIntegral U.toScheme] [IsDominant U.ι]

def Excludes (U : X.Opens) [AlgebraicGeometry.IsIntegral U.toScheme] [IsDominant U.ι]
    (g : U.toScheme ⟶ Y) : Prop :=
  ∀ x : X, x ∉ U → ∃ (r : X.presheaf.stalk x) (b : U.toScheme.functionField),
    r ∈ IsLocalRing.maximalIdeal _ ∧ b ≠ 0 ∧ ∀ n : ℕ, ∃ a : Γ(Y,⊤),
      b = U.toScheme.germToFunctionField ⊤ (g.appTop a) *
        (dominantFunctionFieldMap U.ι (algebraMap _ X.functionField r))^n

theorem inside [AlgebraicGeometry.IsIntegral Z] [IsLocallyNoetherian Z]
    (j : U.toScheme ⟶ Z) [IsDominant j] (p : Z ⟶ X) (q : Z ⟶ Y) (g : U.toScheme ⟶ Y)
    (hp : j ≫ p = U.ι) (hq : j ≫ q = g) (h : Excludes U g) (z : Z) : p z ∈ U := by
  have : IsDominant (j ≫ p) := by rw [hp];infer_instance
  have : IsDominant p := IsDominant.of_comp j p
  by_contra hz
  obtain ⟨r,b,hr,hb,he⟩ := h _ hz
  let s := (p.stalkMap z).hom r
  have hs : s ∈ IsLocalRing.maximalIdeal _ := by
    exact fun hu => hr (IsLocalHom.map_nonunit (f := (p.stalkMap z).hom) _ hu)
  have hf : dominantFunctionFieldMap j (algebraMap _ Z.functionField s) =
      dominantFunctionFieldMap U.ι (algebraMap _ X.functionField r) := by
    rw [show algebraMap _ Z.functionField s = _ from
        (dominantFunctionFieldMap_algebraMap p z r).symm,← RingHom.comp_apply,
      ← dominantFunctionFieldMap_comp]
    congr 2
  obtain ⟨a₀,ha₀⟩ := he 0
  rw [pow_zero,mul_one,← hq,← topComp] at ha₀
  apply hb
  rw [ha₀,← map_zero (dominantFunctionFieldMap j)]
  congr 1
  apply intersection Z z s hs
  intro n
  obtain ⟨a,ha⟩ := he n
  refine ⟨(q.stalkMap z).hom (Y.presheaf.germ ⊤ _ trivial a),?_⟩
  rw [map_mul,map_pow,← top q a z]
  apply (dominantFunctionFieldMap j).injective
  rw [map_mul,map_pow,hf,topComp,hq,← ha,ha₀]

theorem projective [IsLocallyNoetherian Y] [IsLocallyNoetherian X] [QuasiCompact U.ι]
    {s : X ⟶ S} {t : Y ⟶ S} [IsSeparated t] (hs : IsHProjective s)
    (g : U.toScheme ⟶ Y) (hg : g ≫ t = U.ι ≫ s) (h : Excludes U g) :
    IsHProjective g := by
  let Z := OpenGraphClosure.closure s t U g hg
  let p := OpenGraphClosure.projection s t U g hg
  let q := OpenGraphClosure.secondProjection s t U g hg
  let j := OpenGraphClosure.inclusion s t U g hg
  have hd : Dense (U : Set X) := U.isOpen.dense (by
    obtain ⟨u⟩ := (show Nonempty U.toScheme from inferInstance)
    exact ⟨u.val,u.property⟩)
  have : AlgebraicGeometry.IsIntegral Z := OpenGraphClosure.isIntegral_closure s t U g hg hd
  have hq : IsProjectiveMorphism q :=
    IsHProjective.comp_isClosedImmersion (OpenGraphClosure.closureι s t U g hg)
      (IsProjectiveMorphism.baseChange hs t)
  have := isProper_of_isProjectiveMorphism q hq
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian q
  have hj : IsOpenImmersion j := by
    have := OpenGraphClosure.isIso_restrictLift s t U g hg
    rw [show j = _ from (OpenGraphClosure.restrictLift_fst s t U g hg).symm]
    infer_instance
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty j)⟩
  have eq := OpenGraphClosure.inclusion_comp_secondProjection s t U g hg
  have : IsIso j := (isIso_iff_isOpenImmersion_and_surjective j).mpr ⟨hj,⟨fun z => by
    change z ∈ Set.range (⇑j)
    rw [show Set.range (⇑j) = _ from OpenGraphClosure.range_inclusion s t U g hg]
    exact inside j p q g (OpenGraphClosure.inclusion_comp_projection _ _ _ _ _) eq h z⟩⟩
  exact IsProjectiveMorphism.of_iso (asIso j).symm (Iso.refl Y)
    (by
      refine (congrArg (fun a => inv j ≫ a) (show g = j ≫ q from eq.symm)).trans ?_
      simp) hq

end BCHM.Comparison.WallChart.Boundary
end
