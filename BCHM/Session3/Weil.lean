module

public import BCHM.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.NormalExtension.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Geometric.BirationalIsomorphismLocusDVR

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

theorem Variety.compact (X : Variety k) : CompactSpace X.S := by
  obtain ⟨n, i, _, hi, e⟩ := X.quasiProjective
  have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
  have : QuasiCompact X.toSpec := by rw [← e]; infer_instance
  exact QuasiCompact.compactSpace_of_compactSpace X.toSpec

theorem finiteOrderSupport (f : X.F) : (Function.support fun P : Prime X => ord P f).Finite := by
  have := X.compact
  have h : (Function.support (X.S.ord f)).Finite := by
    simpa using (Stacks.Chow.locallyFiniteSupport_ord X.S f).finite_inter_support_of_isCompact
      (W := (Set.univ : Set X.S)) isCompact_univ
  exact h.preimage Subtype.val_injective.injOn

theorem primeStalkDVR (hX : IsNormal X.S) (P : Prime X) :
    IsDiscreteValuationRing (X.S.presheaf.stalk P.val) := by
  have hd : ringKrullDim (X.S.presheaf.stalk P.val) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, P.property]
    rfl
  let R := X.S.presheaf.stalk P.val
  have hp : IsNoetherianRing R ∧ IsLocalRing R ∧ IsDomain R ∧ IsIntegrallyClosed R ∧
      ringKrullDim R = 1 :=
    ⟨inferInstance, inferInstance, inferInstance, IsNormal.stalk_normal P.val, hd⟩
  obtain ⟨_, h⟩ := ((isDiscreteValuationRing_tfae R).out 5 1).mp hp
  exact h


/-- Regularity of a rational function with no divisorial poles. -/
theorem exists_regular_section (hX : IsNormal X.S) (V : X.S.Opens) [Nonempty V]
    (f : X.F) (h : ∀ P : Prime X, P.val ∈ V → 0 ≤ ord P f) :
    ∃ s : Γ(X.S, V), X.S.germToFunctionField V s = f := by
  refine exists_germToFunctionField_eq_of_forall_mem_range X.S V f fun x => ?_
  obtain ⟨A, hA, hx, hAV⟩ := exists_isAffineOpen_mem_and_subset x.property
  have hne : Nonempty A := ⟨⟨x.val, hx⟩⟩
  have hη : genericPoint X.S ∈ A :=
    ((genericPoint_spec X.S).specializes (Set.mem_univ x.val)).mem_open A.isOpen hx
  have hn := (isNormal_iff_forall_affineOpen_normal X.S).mp hX ⟨A, hA⟩ hne
  obtain ⟨s, hs⟩ := hA.exists_germ_eq_of_forall_coheight_eq_one hη hn f
    (fun y hy hc => by
      have := primeStalkDVR hX ⟨y, hc⟩
      exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg f).mpr (h ⟨y, hc⟩ (hAV hy)))
  exact ⟨X.S.presheaf.germ A x.val hx s,
    (X.S.algebraMap_germ_eq_germToFunctionField hx _).trans hs⟩

end BCHM
end
end
