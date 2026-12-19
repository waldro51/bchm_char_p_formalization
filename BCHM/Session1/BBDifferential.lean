module

public import BCHM.Intersection
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Kaehler.Basic

/-! Changing the base field by an automorphism preserves the dimension of
a space of rational sections and the relations between differential wedges. -/

@[expose] public noncomputable section
universe u
namespace BCHM.BB

variable {k l F : Type u} [Field k] [Field l] [Field F] [Algebra k F] [Algebra l F]

private theorem scalarSpan {σ : k ≃+* l}
    (hc : ∀ c, algebraMap l F (σ c) = algebraMap k F c) (S : Set F)
    (x : F) (hx : x ∈ Submodule.span k S) : x ∈ Submodule.span l S := by
  induction hx using Submodule.span_induction with
  | mem _ h => exact Submodule.subset_span h
  | zero => exact zero_mem _
  | add _ _ _ _ h h' => exact add_mem h h'
  | smul c y _ h =>
    rw [Algebra.smul_def, ← hc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ h

theorem finrankSpanTwist (σ : k ≃+* l)
    (hc : ∀ c, algebraMap l F (σ c) = algebraMap k F c) (S : Set F) :
    Module.finrank k (Submodule.span k S) = Module.finrank l (Submodule.span l S) := by
  have hc' (c : l) : algebraMap k F (σ.symm c) = algebraMap l F c := by
    rw [← hc, σ.apply_symm_apply]
  let e : Submodule.span k S ≃+ Submodule.span l S :=
    { toFun := fun x => ⟨x.val, scalarSpan hc S _ x.property⟩
      invFun := fun x => ⟨x.val, scalarSpan hc' S _ x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have h (a : k) (x : Submodule.span k S) : e (a • x) = σ a • e x := by
    apply Subtype.ext
    change a • (x.val : F) = σ a • x.val
    rw [Algebra.smul_def, Algebra.smul_def, hc]
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv σ e σ.bijective h)

private theorem differentialMap (σ : k ≃+* l)
    (hc : ∀ c, algebraMap l F (σ c) = algebraMap k F c) :
    ∃ φ : KaehlerDifferential k F →ₗ[F] KaehlerDifferential l F,
      ∀ x, φ (KaehlerDifferential.D k F x) = KaehlerDifferential.D l F x := by
  let : Algebra k l := σ.toRingHom.toAlgebra
  have : IsScalarTower k l F := IsScalarTower.of_algebraMap_eq fun c => (hc c).symm
  exact ⟨KaehlerDifferential.map k l F F, KaehlerDifferential.map_D k l F F⟩

theorem wedgeTwist (σ : k ≃+* l) (hc : ∀ c, algebraMap l F (σ c) = algebraMap k F c) (n : ℕ) :
    ∃ φ : (⋀[F]^n (KaehlerDifferential k F)) →ₗ[F] (⋀[F]^n (KaehlerDifferential l F)),
      Function.Injective φ ∧ ∀ t : Fin n → F,
        φ (exteriorPower.ιMulti F n (fun i => KaehlerDifferential.D k F (t i))) =
          exteriorPower.ιMulti F n (fun i => KaehlerDifferential.D l F (t i)) := by
  obtain ⟨f, hf⟩ := differentialMap σ hc
  obtain ⟨g, hg⟩ := differentialMap (F := F) σ.symm (fun c => by rw [← hc, σ.apply_symm_apply])
  have h : g.comp f = LinearMap.id := by
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    exact (congrArg g (hf x)).trans (hg x)
  refine ⟨exteriorPower.map n f, ?_, fun t => ?_⟩
  · exact exteriorPower.map_injective g h
  · rw [exteriorPower.map_apply_ιMulti]
    simp only [Function.comp_def, hf]

end BCHM.BB
