module

public import BCHM.Session5.NullParameters
public import BCHM.Session5.NullStratum
public import BCHM.Session5.NullInduction
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Each system of equations requires only countably many families. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Null
open NV
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}

set_option maxHeartbeats 950000 in
theorem oneLocus (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    {L : Divisor X} (hl : AbsNef L) (slice : Slicing k) (hy : IsHProjective Y.toSpec)
    (Z : Set (pullback X.toSpec Y.toSpec : Scheme.{u})) (hz : IsClosed Z) :
    ∃ F : Set (NullIncidence L), F.Countable ∧
      ∀ (C : Curve X), degree C L = 0 → ∀ y, IsClosed ({y} : Set Y.S) →
        Set.range C.f = pullback.fst X.toSpec Y.toSpec ''
          (Z ∩ pullback.snd X.toSpec Y.toSpec ⁻¹' {y}) → ∃ A ∈ F, Represents A C := by
  let P : Scheme.{u} := pullback X.toSpec Y.toSpec
  let p := pullback.fst X.toSpec Y.toSpec
  let q := pullback.snd X.toSpec Y.toSpec
  let U := Dimension.CurveTheory.point k
  have hπ : ProjectiveOver (U := U) X.toSpec := ⟨hp,Category.comp_id _⟩
  have hq := IsProjectiveMorphism.baseChange hp Y.toSpec
  have : IsProper q := isProper_of_isProjectiveMorphism _ hq
  have := Y.compact
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace q
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian q
  have : AlgebraicGeometry.IsNoetherian P := {}
  suffices aux : ∃ F : Set (NullIncidence L), F.Countable ∧
      ∀ (C : Curve X), degree C L = 0 → ∀ y, IsClosed ({y} : Set Y.S) →
        ∀ j : C.T.S ⟶ P, Set.range j = Z ∩ q ⁻¹' {y} → j ≫ p = C.f →
          ∃ A ∈ F, Represents A C by
    obtain ⟨F,hF,h⟩ := aux
    refine ⟨F,hF,fun C hc y hy' he => ?_⟩
    obtain ⟨j,hj,hr⟩ := overClosedParameter hπ Y.toSpec (Category.comp_id _) Z y hy' C he
    exact h C hc y hy' j hr hj
  refine inductionLocus p q L (fun W hw => ?_) ⟨Z,hz⟩
  let I := Scheme.IdealSheafData.vanishingIdeal W
  let i := I.subschemeι
  have hi : Set.range i = (W : Set P) := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have : IrreducibleSpace I.subscheme :=
    Scheme.IdealSheafData.irreducibleSpace_subscheme _ _ (hi.symm ▸ hw)
  have : AlgebraicGeometry.IsIntegral I.subscheme :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  have := LocallyOfFiniteType.isLocallyNoetherian i
  have hproj := IsHProjective.comp_isClosedImmersion i hq
  let T : Variety k := ⟨I.subscheme,(i ≫ q) ≫ Y.toSpec,
    Resolution.quasiProjective_comp (X := Y) (i ≫ q) hproj⟩
  have hk : (i ≫ p) ≫ X.toSpec = T.toSpec := by
    change (i ≫ p) ≫ X.toSpec = (i ≫ q) ≫ Y.toSpec
    rw [Category.assoc,Category.assoc,pullback.condition]
  have hinj (y : Y.S) (hy : IsClosed ({y} : Set Y.S)) :
      Set.InjOn (i ≫ p) ((i ≫ q) ⁻¹' {y}) := fun x hx t ht he =>
    i.isClosedEmbedding.injective
      (injectiveOverClosed (U := U) X.toSpec Y.toSpec (Category.comp_id _) y hy
        (show i x ∈ q ⁻¹' {y} from hx) (show i t ∈ q ⁻¹' {y} from ht) he)
  obtain ⟨D,F,hD,hne,hF,h⟩ := stratum hn hl slice (T := T) (i ≫ q) ⟨hproj,rfl⟩ hy
    (i ≫ p) hk hinj
  let E : Closeds P := ⟨i '' D,i.isClosedEmbedding.isClosedMap _ hD⟩
  have hlt : E < W := by
    refine lt_of_le_not_ge (Set.image_subset_range _ _ |>.trans hi.le) (fun he => ?_)
    apply hne
    refine Set.eq_univ_of_forall fun t => ?_
    obtain ⟨x,hx,hx'⟩ := he (hi.le (Set.mem_range_self t))
    exact i.isClosedEmbedding.injective hx' ▸ hx
  refine ⟨E,F,hlt,hF,fun C hc y hy j he hj hout => ?_⟩
  obtain ⟨l,hl⟩ := factorReduced i j (he.le.trans (Set.inter_subset_left.trans hi.ge))
  have el (x : C.T.S) : i (l x) = j x := congrArg (fun g : C.T.S ⟶ P => g x) hl
  apply h C hc y hy
  · refine ⟨l,Set.Subset.antisymm ?_ ?_,by rw [← Category.assoc,hl,hj]⟩
    · rintro _ ⟨x,rfl⟩
      change q (i (l x)) = y
      rw [el]
      exact (he.le (Set.mem_range_self x)).2
    · intro t ht
      obtain ⟨x,hx⟩ := he.ge (show i t ∈ (W : Set P) ∩ q ⁻¹' {y} from
        ⟨hi.le (Set.mem_range_self t),ht⟩)
      exact ⟨x,i.isClosedEmbedding.injective ((el x).trans hx)⟩
  · intro hs
    apply hout
    intro t ht
    obtain ⟨x,rfl⟩ := hi.ge (he.le ht).1
    exact ⟨x,hs (he.le ht).2,rfl⟩

theorem allLoci (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    {L : Divisor X} (hl : AbsNef L) (slice : Slicing k) :
    ∃ F : Set (NullIncidence L), F.Countable ∧
      ∀ (C : Curve X), degree C L = 0 → ∃ A ∈ F, Represents A C := by
  obtain ⟨R,hR,_,hr⟩ := Row.countableSystems X
  have : Countable R := hR.to_subtype
  let S := Σ n : ℕ, Fin n → R
  let D (s : S) (i : Fin s.1) := (s.2 i).val
  choose Y Z hY hZ hh using fun s : S => locus hp (D s)
  choose F hF h using fun s : S => oneLocus hn hp hl slice (hY s) (Z s) (hZ s)
  refine ⟨⋃ s, F s,Set.countable_iUnion hF,fun C hc => ?_⟩
  have := X.quasiProjective.isSeparated
  have : IsProper (C.f ≫ X.toSpec) := by
    rw [C.overK]
    exact isProper_of_isProjectiveMorphism _ C.proper
  have := IsProper.of_comp C.f X.toSpec
  obtain ⟨n,E,c,hE,he⟩ := hr (Set.range C.f) C.f.isClosedMap.isClosed_range
  let s : S := ⟨n,fun i => ⟨E i,hE i⟩⟩
  obtain ⟨y,hy,hy'⟩ := hh s c
  obtain ⟨A,hA,ha⟩ := h s C hc y hy (he.trans hy')
  exact ⟨A,Set.mem_iUnion.mpr ⟨s,hA⟩,ha⟩

end BCHM.NR.Null
end
