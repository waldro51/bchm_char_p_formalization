module

public import BCHM.Session1.ResidueConnecting
public import BCHM.Session1.ResidueLabels
public import Mathlib.CategoryTheory.Sites.Continuous

/-! From a Kummer family and a finite set of test points to
representatives of the difference of two classes on a neighbourhood. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
universe u v w w'
namespace BCHM.Session1.Lattice

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasColimitsOfSize.{v,v} AddCommGrpCat.{w}]
    [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
    [EnoughInjectives (Sheaf K AddCommGrpCat.{w})]
    [HasExt.{w'} (Sheaf K AddCommGrpCat.{w})]

abbrev presentation (G : Sheaf K AddCommGrpCat.{w}) :=
  ShortComplex.cokernelSequence (Injective.ι G)

theorem presentation_exact (G : Sheaf K AddCommGrpCat.{w}) : (presentation G).ShortExact :=
  .mk' (ShortComplex.cokernelSequence_exact _) (inferInstanceAs (Mono (Injective.ι G))) inferInstance

variable [PreservesFilteredColimitsOfSize.{v,v} (forget AddCommGrpCat.{w})]
    (B : C ⥤ D) [B.IsContinuous J K]
    [(B.sheafPushforwardContinuous AddCommGrpCat.{w} J K).Additive]
    [PreservesFiniteLimits (B.sheafPushforwardContinuous AddCommGrpCat.{w} J K)]
    {T : C} (hT : IsTerminal T) {U : D} (hU : IsTerminal U)
    (G : Sheaf K AddCommGrpCat.{w}) (ℓ : ℕ) (A : ℕ → Sheaf K AddCommGrpCat.{w})
    (j : ∀ n, A n ⟶ G) (w₀ : ∀ n, j n ≫ (ℓ^n • 𝟙 G) = 0)
    {X : Type*} (P : X → GrothendieckTopology.Point.{v} J)
    [∀ x, (GrothendieckTopology.Point.sheafFiber (A := AddCommGrpCat.{w}) (P x)).Additive]
    [∀ x, PreservesFiniteLimits (GrothendieckTopology.Point.sheafFiber (A := AddCommGrpCat.{w}) (P x))]
    [∀ x, PreservesFiniteColimits (GrothendieckTopology.Point.sheafFiber (A := AddCommGrpCat.{w}) (P x))]

include hT in
theorem class_labels (h : ∀ n, (ShortComplex.mk (j n) _ (w₀ n)).ShortExact)
    {Z : Set X}
    (hz : ∀ x, ∃ y ∈ Z, ∃ e : P y ⟶ P x, ∀ q, q ≤ 2 →
      Function.Bijective (e.sheafFiber.app
        (((B.sheafPushforwardContinuous AddCommGrpCat.{w} J K).rightDerived q).obj (A 1)))) :
    ∃ c : ∀ n, Sheaf.H.{w'} G 1 → ∀ y : Z, ((P y.val).sheafFiber.obj
        (((B.sheafPushforwardContinuous AddCommGrpCat.{w} J K).rightDerived 2).obj (A n)) :
        AddCommGrpCat.{w}),
    ∀ n, 0 < n → ∀ a b, c n a = c n b → ∀ x,
      ∃ (Y : C) (_ : (P x).fiber.obj Y) (z : (presentation G).X₃.obj.obj (op U))
        (v : (presentation G).X₂.obj.obj (op (B.obj Y)))
        (t : (presentation G).X₃.obj.obj (op (B.obj Y))),
        connect hU (presentation_exact G) z = a - b ∧
        (presentation G).g.hom.app (op (B.obj Y)) v + ℓ^n • t =
          (presentation G).X₃.obj.map (hU.from (B.obj Y)).op z := by
  let S := presentation G
  have hi : Injective S.X₂ := inferInstanceAs (Injective (Injective.under G))
  let Q := B.sheafPushforwardContinuous AddCommGrpCat.{w} J K
  obtain ⟨c,hc⟩ := labels Q (S := S) ℓ A j w₀ P (presentation_exact G) h hT hz
  choose u hu using connect_surjective.{_,_,w,w'} hU (presentation_exact G)
  let r := S.X₃.obj.map (hU.from (B.obj T)).op
  refine ⟨fun n a => c n (r (u a)), fun n hn a b he x => ?_⟩
  obtain ⟨Y,y,v,t,ht⟩ := hc n hn _ _ he x
  refine ⟨Y,y,u a - u b,v,t,?_,?_⟩
  · rw [map_sub]
    exact congrArg₂ (· - ·) (hu a) (hu b)
  change S.X₃.obj.obj (op (B.obj Y)) at t
  change S.g.hom.app (op (B.obj Y)) v + ℓ^n • t =
    S.X₃.obj.map (B.map (hT.from Y)).op (r (u a) - r (u b)) at ht
  rw [← map_sub] at ht
  unfold r at ht
  rw [← CategoryTheory.Functor.map_comp_apply,← op_comp,
    hU.hom_ext (B.map (hT.from Y) ≫ hU.from (B.obj T)) (hU.from (B.obj Y))] at ht
  exact ht

end BCHM.Session1.Lattice
end