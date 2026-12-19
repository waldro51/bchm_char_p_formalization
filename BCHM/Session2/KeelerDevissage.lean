module

public import StacksFrontier.AlgebraicGeometry.CoherentDevissage.IdealPushforwardCriterion
public import StacksFrontier.AlgebraicGeometry.CoherentDevissage.HigherRankIrreducibleCriterion
public import StacksFrontier.AlgebraicGeometry.CoherentDevissage.IrreducibleSupportCriterion

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.AlgebraicGeometry

universe u

namespace BCHM.Comparison.Keeler

/-- For an extension-closed property, one may reduce to direct images of ideal
sheaves on integral closed subschemes, with induction on the support. -/
theorem devissage {X : Scheme.{u}} [IsNoetherian X]
    (P : X.Modules → Prop) (zero : P (⊤_ X.Modules))
    (ext : ∀ S : ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent → P S.X₁ → P S.X₃ → P S.X₂)
    (step : ∀ {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
      (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule),
      I.toSheafOfModules.IsQuasicoherent →
        let M := (Scheme.Modules.pushforward i).obj I.toSheafOfModules
        M.IsCoherent → (∀ G : X.Modules, G.IsCoherent → G.supp ⊂ M.supp → P G) → P M) :
    ∀ F : X.Modules, F.IsCoherent → P F := by
  suffices ∀ A : Closeds X, ∀ F : X.Modules, F.IsCoherent → F.supp ⊆ A → P F from
    fun F hF => this ⊤ F hF (Set.subset_univ _)
  intro A
  induction A using WellFoundedLT.induction with
  | ind A ih =>
    apply CoherentDevissage.property_of_isCoherent X (fun F => F.supp ⊆ A → P F)
    · exact fun _ => zero
    · intro S hs h₁ h₂ h₃ p₁ p₃ h
      rw [HigherRankIrreducibleDevissage.supp_shortExact S hs, Set.union_subset_iff] at h
      exact ext S hs h₁ h₂ h₃ (p₁ h.1) (p₃ h.2)
    · intro Z i hi hz I hI hm
      have := hI
      apply step i I hI (IrreducibleSupportDevissage.coherent_pushforward_ideal i I)
      intro G hg hsub
      have : G.IsFiniteType := hg.isFiniteType
      exact ih ⟨G.supp, SheafOfModules.isClosed_supp G⟩
        ⟨hsub.1.trans hm, fun h => hsub.2 (hm.trans h)⟩ G hg (Set.Subset.rfl)

theorem kernel_coherent {X : Scheme.{u}} {F G : X.Modules} (f : F ⟶ G)
    (hF : F.IsCoherent) (hG : G.IsCoherent) : (kernel f).IsCoherent := by
  have := HigherRankIrreducibleDevissage.isWeakSerreClass_isCoherent (X := X)
  exact (show ObjectProperty X.Modules from fun M => M.IsCoherent).prop_kernel f hF hG

end BCHM.Comparison.Keeler

end
