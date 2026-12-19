module

public import BCHM.Session1.DualTests
public import BCHM.Session3.ParameterForms
import StacksFrontier.FieldTheory.KaehlerDifferential.CartierEquality
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! Differential frames on a smooth variety. Smoothness at the generic
point suffices for the dimension computation over imperfect fields. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Duality
variable {k : Type u} [Field k] {X P : Variety k}


open KaehlerDifferential
attribute [local instance] Variety.scalars
variable {n : ℕ}

theorem formal_smooth (hs : Smooth P.toSpec) (x : P.S) :
    letI := stalkBase P x
    Algebra.FormallySmooth k (P.S.presheaf.stalk x) := by
  letI := stalkBase P x
  obtain ⟨U, hu, hx, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let a := P.toSpec.appLE ⊤ U le_top
  letI : Algebra k Γ(P.S,U) := (a.hom.comp e.hom).toAlgebra
  have sm : (a.hom.comp e.hom).Smooth :=
    RingHom.Smooth.comp (RingHom.Smooth.of_bijective
      ((Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.bijective))
      (P.toSpec.smooth_appLE (isAffineOpen_top _) hu le_top)
  have : Algebra.Smooth k Γ(P.S,U) := sm.toAlgebra
  let R := P.S.presheaf.stalk x
  letI : Algebra Γ(P.S,U) R := P.S.presheaf.algebra_section_stalk ⟨x,hx⟩
  have hc (z : k) : (P.S.presheaf.germ U x hx).hom (algebraMap k Γ(P.S,U) z) =
      algebraMap k R z := TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have : IsScalarTower k Γ(P.S,U) R := IsScalarTower.of_algebraMap_eq fun z => (hc z).symm
  let M := (hu.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
  have : IsLocalization M R := hu.isLocalization_stalk ⟨x,hx⟩
  have : Algebra.FormallySmooth Γ(P.S,U) R := Algebra.FormallySmooth.of_isLocalization M
  exact Algebra.FormallySmooth.comp k Γ(P.S,U) R

theorem differential_rank (hs : Smooth X.toSpec) (hd : topologicalKrullDim X.S = n) :
    Module.finrank X.F (KaehlerDifferential k X.F) = n := by
  obtain ⟨hft,htr⟩ := X.genericDimension
  have : Algebra.FormallySmooth k X.F := formal_smooth hs (genericPoint X.S)
  have h0 : Module.finrank X.F (Algebra.H1Cotangent k X.F) = 0 :=
    Module.finrank_zero_of_subsingleton
  obtain ⟨_,_,h⟩ := trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent k X.F
  rw [h0,Nat.cast_zero,sub_zero] at h
  rw [Int.ofNat_inj.mp h] at htr
  exact_mod_cast htr.symm.trans hd

theorem smooth_line (hs : Smooth X.toSpec) (hd : topologicalKrullDim X.S = n) :
    Module.finrank X.F (⋀[X.F]^n (KaehlerDifferential k X.F)) = 1 := by
  have := X.genericDimension.1
  rw [exteriorPower.finrank_eq,differential_rank hs hd,Nat.choose_self]

theorem stalk_parameters {R K : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Field K] [Algebra k R] [Algebra k K] [Algebra R K] [IsScalarTower k R K]
    [IsFractionRing R K] [Algebra.FormallySmooth k R] [Algebra.EssFiniteType k R]
    (hr : Module.finrank K (KaehlerDifferential k K) = n) :
    ∃ s : Fin n → R, Submodule.span R (Set.range fun i => D k R (s i)) = ⊤ := by
  have : Module.Projective R (KaehlerDifferential k R) :=
    Algebra.FormallySmooth.projective_kaehlerDifferential
  obtain ⟨ι,t,b,hb⟩ := Module.exists_basis_of_span_of_flat (D k R) (span_range_derivation k R)
  have : Finite ι := Module.Finite.finite_basis b
  letI := Fintype.ofFinite ι
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := K) (nonZeroDivisors R)
  have hc := KaehlerDifferential.isBaseChange_of_formallyEtale k R K
  have he : Fintype.card ι = n := (Module.finrank_eq_card_basis (hc.basis b)).symm.trans hr
  let e := Fintype.equivFinOfCardEq he
  refine ⟨t ∘ e.symm,?_⟩
  have ht : (fun i => D k R ((t ∘ e.symm) i)) = b ∘ e.symm := funext fun i => (hb _).symm
  rw [ht,e.symm.surjective.range_comp,b.span_eq]

theorem smooth_parameters (hs : Smooth X.toSpec) (hd : topologicalKrullDim X.S = n)
    (x : X.S) : letI := X.stalkScalars x
      ∃ s : Fin n → X.S.presheaf.stalk x,
        Submodule.span (X.S.presheaf.stalk x) (Set.range fun i => D k _ (s i)) = ⊤ := by
  letI := X.stalkScalars x
  have := formal_smooth hs x
  have := X.stalk_essFinite x
  have := stalk_tower (P := X) x
  exact stalk_parameters (R := X.S.presheaf.stalk x) (K := X.S.functionField)
    (differential_rank hs hd)

end BCHM.Session1.Duality
end
