module
public import BCHM.Session2.DilutionStrata
public import BCHM.Session2.AdjunctionAffine
public import BCHM.Session2.DilutionRegular
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Regular
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! The local ring of a reduced component on a strict crossing chart is
regular. The finite normalization therefore induces the quotient map on
the local ring of the ambient variety. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
open Comparison
variable {k : Type u} [Field k] {X Y W : Variety k} {P : Prime X}

theorem kerBranch (i : Y.S ⟶ X.S) (hi : IsClosedImmersion i)
    (him : Set.range i = P.locus) :
    i.ker = Dilution.branchIdeal P := by
  have he : i.ker.support = Closeds.closure {P.val} := by
    ext x
    change x ∈ (i.ker.support : Set X.S) ↔ x ∈ P.locus
    rw [Scheme.Hom.support_ker,him,(show IsClosed P.locus from isClosed_closure).closure_eq]
  rw [Dilution.branchIdeal,← he,Scheme.IdealSheafData.vanishingIdeal_support]
  refine le_antisymm (Scheme.IdealSheafData.le_radical _) (fun A => ?_)
  rw [Scheme.IdealSheafData.radical_ideal,Scheme.Hom.ker_apply]
  rintro t ⟨n,hn⟩
  rw [RingHom.mem_ker,map_pow] at hn
  exact RingHom.mem_ker.mpr (isNilpotent_iff_eq_zero.mp ⟨n,hn⟩)

theorem regularParam {A : Type*} [CommRing A] [IsRegularLocalRing A]
    {d : ℕ} (hd : ringKrullDim A = d) (u : Fin d → A)
    (hu : Ideal.span (Set.range u) = IsLocalRing.maximalIdeal A) (i : Fin d) :
    IsRegularLocalRing (A ⧸ Ideal.span {u i}) := by
  have h := Dilution.paramQuotient hd u hu {i}
  rw [Finset.coe_singleton,Set.image_singleton] at h
  exact h

theorem normalizationQuotient (a : Modification W Y) (ha : AlgebraicGeometry.IsFinite a.f)
    (i : Y.S ⟶ X.S) (hi : IsClosedImmersion i) (him : Set.range i = P.locus)
    (y : W.S) (hs : IsRegularLocalRing (X.S.presheaf.stalk (i (a.f y))
      ⧸ IdealSheafData.stalk (Dilution.branchIdeal P) (i (a.f y)))) :
    Function.Surjective ((a.f ≫ i).stalkMap y) ∧
    RingHom.ker ((a.f ≫ i).stalkMap y).hom =
      IdealSheafData.stalk (Dilution.branchIdeal P) (i (a.f y)) := by
  have he : IdealSheafData.stalk (Dilution.branchIdeal P) (i (a.f y)) =
      RingHom.ker (i.stalkMap (a.f y)).hom := by
    rw [← kerBranch i hi him,IdealSheafData.stalk_ker_of_isClosedImmersion]
  rw [he] at hs ⊢
  have : IsRegularLocalRing (Y.S.presheaf.stalk (a.f y)) :=
    IsRegularLocalRing.of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective (f := (i.stalkMap (a.f y)).hom)
        (i.stalkMap_surjective (a.f y)))
  have := IsRegularLocalRing.uniqueFactorizationMonoid (Y.S.presheaf.stalk (a.f y))
  have := Y.compact
  have : AlgebraicGeometry.IsNoetherian Y.S := ⟨⟩
  obtain ⟨U,hy,h⟩ := exists_isIso_restrict_of_finite_fiber_of_normal a.f a.birational
    (a.f y) (a.f.finite_preimage_singleton (a.f y))
  let x : a.f ⁻¹ᵁ U := ⟨y,hy⟩
  have : IsIso (a.f.stalkMap y) :=
    (MorphismProperty.arrow_mk_iso_iff (P := .isomorphisms _)
      (morphismRestrictStalkMap a.f U x)).mp (((isIso_iff_isIso_stalkMap _).mp h).2 x)
  have hb := ConcreteCategory.bijective_of_isIso (a.f.stalkMap y)
  rw [Scheme.Hom.stalkMap_comp]
  refine ⟨hb.2.comp (i.stalkMap_surjective _),?_⟩
  ext z
  change a.f.stalkMap y (i.stalkMap (a.f y) z) = 0 ↔ i.stalkMap (a.f y) z = 0
  exact ⟨fun h => hb.1 (h.trans (map_zero _).symm),fun h => by rw [h,map_zero]⟩

theorem surjectiveOnCrossing (a : Modification W Y) (ha : AlgebraicGeometry.IsFinite a.f)
    (i : Y.S ⟶ X.S) (hi : IsClosedImmersion i) (him : Set.range i = P.locus)
    (y : W.S) {B : Divisor X} (hp : B P ≠ 0) (hs : SNCAt B (i (a.f y))) :
    Function.Surjective ((a.f ≫ i).stalkMap y) := by
  have hm : i (a.f y) ∈ P.locus := him ▸ Set.mem_range_self _
  obtain ⟨hr,n,t,hd,ht,j,_,he⟩ := hs
  let q := j ⟨P,hp,hm⟩
  have hreg := regularParam hd t ht q
  have he' := Dilution.branchStalk P (specializes_iff_mem_closure.mpr hm) (t q)
    (he ⟨P,hp,hm⟩)
  exact (normalizationQuotient a ha i hi him y (by rw [he']; exact hreg)).1

theorem liftByStalk (ν : Normalization P Y) (Q : Prime Y)
    (hs : Function.Surjective (ν.ι.stalkMap Q.val)) (t : Y.F) (ht : 0 ≤ ord Q t) :
    t ∈ LocalImage ν 0 (ν.ι Q.val) := by
  have := primeDVR ν.normal Q
  obtain ⟨a,rfl⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := Q.val) t).mpr ht
  obtain ⟨b,rfl⟩ := hs a
  refine ⟨_,.inr fun E hE => ?_,Session1.restrict_germ ν.ι Q.val b⟩
  rw [Finsupp.zero_apply,add_zero]
  exact (Modification.identity X).pull_germ_nonneg E hE b

theorem unitInOpen {K B : Divisor X} (h : SubPair K B) (P : Prime X) (he : B P = 1)
    {V : X.S.Opens} (hv : ∀ (T : Variety k), IsNormal T.S →
      ∀ (a : Modification T X) (E : Prime T), LogDiscrepancy a K B E 0 → a.f E.val ∈ V) :
    P.val ∈ V := by
  obtain ⟨d,hd⟩ := (pullbackCoeffUnique h.1 h.1 (.identity X) P _ h.2.2).exists
  have h' := identityCoeff _ _ hd
  rw [Finsupp.add_apply,he,add_comm] at h'
  exact hv X h.1 (.identity X) P ⟨K,h.2.1,fun R S hs => congrArg K (Subtype.ext hs),
    by rw [sub_zero,← h']; exact hd⟩

end BCHM.Adjunction
end
