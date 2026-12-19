module

public import BCHM.Divisors
import BCHM.Session2.ResolutionStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Sections over a normal base and composition of Stein contractions. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y W U Z : Variety k}

private theorem appGerm (a : Modification W X) (O : X.S.Opens)
    [Nonempty O] [Nonempty (a.f ⁻¹ᵁ O)] (s : Γ(X.S,O)) :
    W.S.germToFunctionField _ (a.f.app O s) = a.pull (X.S.germToFunctionField O s) := by
  obtain ⟨x, hx⟩ := Classical.choice (show Nonempty (a.f ⁻¹ᵁ O) from inferInstance)
  rw [← W.S.algebraMap_germ_eq_germToFunctionField hx,
    ← Scheme.Hom.germ_stalkMap_apply a.f O x hx, a.pull_stalk,
    X.S.algebraMap_germ_eq_germToFunctionField (x := a.f x) (U := O) hx]

/-- Regular sections descend across a projective birational morphism to a
normal variety, by testing the lifted function at every height-one point. -/
theorem contractionOfModification (a : Modification W X) (hx : IsNormal X.S) :
    Contraction a.f := by
  refine ⟨a.projective, hx, Resolution.surjective a, fun V => ?_⟩
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  by_cases he : V = ⊥
  · subst V
    have : Subsingleton Γ(W.S, a.f ⁻¹ᵁ ⊥) := by rw [Scheme.Hom.preimage_bot]; infer_instance
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  have hv : (V : Set X.S).Nonempty := Set.ne_empty_iff_nonempty.mp
    (fun e => he (Opens.ext e))
  have : Nonempty V := hv.to_subtype
  have : Nonempty (a.f ⁻¹ᵁ V) := by
    obtain ⟨x, hm⟩ := hv
    obtain ⟨w, rfl⟩ := Resolution.surjective a x
    exact ⟨⟨w,hm⟩⟩
  constructor
  · intro s t e
    apply X.S.germToFunctionField_injective V
    apply a.pull.injective
    rw [← appGerm a V, ← appGerm a V, e]
  intro t
  let f := a.pull.symm (W.S.germToFunctionField _ t)
  have hreg (P : Prime X) (hp : P.val ∈ V) : 0 ≤ ord P f := by
    obtain ⟨E, he⟩ := (a.primeOver hx P).exists
    have hc : Order.coheight (a.f E.val) = 1 := by rw [he, P.property]
    rw [ord, ← he, ← Resolution.ord_pull a hx E.val hc]
    unfold f
    rw [a.pull.apply_symm_apply]
    have hE : E.val ∈ a.f ⁻¹ᵁ V := show a.f E.val ∈ V from he.symm ▸ hp
    by_cases ht : t = 0
    · subst t
      simp
    exact Scheme.ord_algebraMap_section_nonneg ⟨E.val, hE⟩ ht
  obtain ⟨s, hs, _⟩ := regularInCodimensionOne hx V f hreg
  refine ⟨s, W.S.germToFunctionField_injective _ ?_⟩
  rw [appGerm, hs]
  exact a.pull.apply_symm_apply _

theorem contractionComp {f : X.S ⟶ Y.S} {g : Y.S ⟶ U.S}
    (hf : Contraction f) (hg : Contraction g) : Contraction (f ≫ g) := by
  refine ⟨⟨IsProjectiveMorphism.comp hf.1.1 hg.1.1, by rw [Category.assoc, hg.1.2, hf.1.2]⟩,
    hg.2.1, hg.2.2.1.comp hf.2.2.1, fun V => ?_⟩
  rw [Scheme.Hom.comp_app]
  exact IsIso.comp_isIso' (hg.2.2.2 V) (hf.2.2.2 _)

end BCHM.NV
