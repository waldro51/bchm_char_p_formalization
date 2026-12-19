module

public import BCHM.Session4.FibreDivisor
public import BCHM.Session4.FibreNef
public import BCHM.Session4.StageBig
public import BCHM.Session4.KeelLift
public import BCHM.Session4.GenericReduction
public import BCHM.Comparison
import BCHM.Session1.ProjectiveAmple
import Mathlib.Tactic.Abel
import BCHM.Session2.Shifts
import StacksFrontier.Topology.Dimension.NowhereDense

/-! The equal-dimensional case of the fibre criterion. A section
downstairs bounds any finite set of vertical poles. This makes a
positive representative after subtracting an ample divisor, so that
the Frobenius extension theorem applies. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session1
variable {k : Type u} [Field k] {d : ℕ} {X Y : Variety k}
  {L : Line X.S} {π : X.S ⟶ Y.S}

/-- Bound a divisor supported above proper closed subsets by a
principal divisor pulled back from the affine base. -/
theorem principalBoundWhenVertical [IsAffine Y.S] (f : X.S ⟶ Y.S)
    (hf : Function.Surjective f) (hx : IsNormal X.S) (D : Divisor X)
    (hv : ∀ P ∈ D.support, f P.val ≠ genericPoint Y.S) :
    ∃ (J : Divisor X) (t : X.F), Principal J t ∧ D ≤ J ∧
      ∀ P : Prime X, f P.val = genericPoint Y.S → J P = 0 := by
  let C := ⋃ P ∈ D.support, closure ({f P.val} : Set Y.S)
  have hC : IsClosed C := isClosed_biUnion_finset (fun _ _ => isClosed_closure)
  have hη : genericPoint Y.S ∉ C := by
    intro hη
    obtain ⟨P,hP,hpre⟩ := Set.mem_iUnion₂.mp hη
    exact hv P hP
      (((specializes_iff_mem_closure.mpr hpre).antisymm (genericPoint_specializes _)).eq)
  obtain ⟨_,⟨_,⟨r,rfl⟩,rfl⟩,hrη,hr⟩ :=
    (isBasis_basicOpen Y.S).exists_subset_of_mem_open hη hC.isOpen_compl
  have hrne : r ≠ 0 := fun he => by
    rw [he,Scheme.basicOpen_zero] at hrη
    exact hrη
  let : Surjective f := ⟨hf⟩
  let : IsDominant f := ⟨hf.denseRange⟩
  let : IsSchemeTheoreticallyDominant f := .of_isDominant f
  have := X.compact
  have : QuasiCompact f := quasiCompact_of_compactSpace _
  let s := f.appTop r
  have hs : s ≠ 0 := fun he =>
    hrne (f.app_injective ⊤ (he.trans (map_zero _).symm))
  letI : Nonempty (⊤ : X.S.Opens) := ⟨⟨genericPoint X.S,trivial⟩⟩
  let t := X.S.germToFunctionField ⊤ s
  have ht : t ≠ 0 := fun he =>
    hs (X.S.germToFunctionField_injective ⊤ (he.trans (map_zero _).symm))
  obtain ⟨B,hB,_⟩ := principalExists t ht
  have hg (P : Prime X) : X.S.presheaf.germ ⊤ P.val (Opens.mem_top _) s ≠ 0 :=
    fun he => hs ((germ_injective_of_isIntegral X.S P.val (Opens.mem_top _))
      (he.trans (map_zero _).symm))
  have hBpos : 0 ≤ B := by
    intro P
    rw [Finsupp.zero_apply,hB.2,ord,show t = X.S.germToFunctionField ⊤ s from rfl,
      ← X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top P.val)]
    exact_mod_cast Scheme.ord_algebraMap_nonneg (hg P)
  have hBsupp (P : Prime X) (hP : P ∈ D.support) : 0 < B P := by
    have := RationalFrames.discrete hx P.property
    have hu : ¬ IsUnit (X.S.presheaf.germ ⊤ P.val (Opens.mem_top _) s) := by
      intro hu
      have hmem : P.val ∈ X.S.basicOpen s := (X.S.mem_basicOpen_top s P.val).mpr hu
      rw [← Scheme.preimage_basicOpen_top f r] at hmem
      exact hr hmem (Set.mem_iUnion₂.mpr ⟨P,hP,subset_closure rfl⟩)
    have he := (Scheme.mem_maximalIdeal_iff_one_le_ord (hg P)).mp
      (hu : X.S.presheaf.germ ⊤ P.val (Opens.mem_top _) s ∈
        IsLocalRing.maximalIdeal _)
    rw [hB.2,ord,show t = X.S.germToFunctionField ⊤ s from rfl,
      ← X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top P.val)]
    exact_mod_cast (zero_lt_one.trans_le he)
  obtain ⟨n,hn⟩ := exists_nat_gt (∑ P ∈ D.support, |D P / B P|)
  refine ⟨n • B,t^n,Comparison.principalPow hB n,fun P => ?_,?_⟩
  by_cases hP : P ∈ D.support
  · rw [Finsupp.smul_apply,nsmul_eq_mul,mul_comm]
    exact (div_le_iff₀' (hBsupp P hP)).mp ((le_abs_self _).trans
      ((Finset.single_le_sum (f := fun Q => |D Q / B Q|) (fun _ _ => abs_nonneg _) hP).trans hn.le))
  · rw [Finsupp.notMem_support_iff.mp hP]
    exact nsmul_nonneg hBpos n P
  · intro P hP
    have hp : P.val ∈ X.S.basicOpen s := by
      rw [← Scheme.preimage_basicOpen_top f r]
      change f P.val ∈ Y.S.basicOpen r
      rwa [hP]
    have hu := (X.S.mem_basicOpen_top s P.val).mp hp
    have hz : ord P t = 0 := by
      rw [show t = X.S.germToFunctionField ⊤ s from rfl,ord,
        ← X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top P.val)]
      exact Scheme.ord_algebraMap_eq_zero_of_isUnit hu
    rw [Finsupp.smul_apply,hB.2,hz,Int.cast_zero,smul_zero]

theorem principalBoundOfEqualDimension [IsAffine Y.S] (f : X.S ⟶ Y.S)
    (hp : ProjectiveOver f) (hf : Function.Surjective f)
    (hd : topologicalKrullDim X.S = topologicalKrullDim Y.S)
    (hx : IsNormal X.S) (D : Divisor X) :
    ∃ (J : Divisor X) (t : X.F), Principal J t ∧ D ≤ J := by
  obtain ⟨J,t,hJ,hle,_⟩ := principalBoundWhenVertical f hf hx D
    (fun P _ => verticalOfGenericDimensionZero f hp hf hd P)
  exact ⟨J,t,hJ,hle⟩

theorem supportGeneration (ih : ConnectedCase k d) [IsAffine Y.S]
    (hp : ProjectiveOver π) (hd : topologicalKrullDim X.S ≤ (d+1 : ℕ))
    (hf : ∀ y, Fibrewise π L y) (E : Divisor X) :
    ∃ (T : Scheme.{u}) (i : T ⟶ X.S) (n : ℕ), IsClosedImmersion i ∧
      Set.range i = support E ∧ 0 < n ∧ Generates L i n ⊤ := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  have hc : IsClosed (support E) := isClosed_biUnion_finset (fun _ _ => isClosed_closure)
  have hn : IsNowhereDense (support E) := by
    rw [IsNowhereDense,hc.closure_eq]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨P,_,hP⟩ := Set.mem_iUnion₂.mp
      (show genericPoint X.S ∈ support E from interior_subset
        ((genericPoint_specializes x).mem_open isOpen_interior hx))
    have he := ((specializes_iff_mem_closure.mpr hP).antisymm (genericPoint_specializes P.val)).eq
    have h := P.property
    rw [he,show Order.coheight (genericPoint X.S) = 0 from
      Order.coheight_eq_zero.mpr (fun _ _ => genericPoint_specializes _)] at h
    exact zero_ne_one h
  let C : Closeds X.S := ⟨support E,hc⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  let i := I.subschemeι
  have ht : topologicalKrullDim I.subscheme ≤ d :=
    (Session4.dimReduced C).le.trans (hn.topologicalKrullDim_le_of_le_natCast_succ hc d hd)
  have hπ : IsHProjective (i ≫ π) := IsProjectiveMorphism.comp
    (Resolution.finiteProjective (X := X) i) hp.1
  obtain ⟨n,hn',hg⟩ := steinReductionAt ih Y.toSpec (Session4.finiteTypeStructure Y) Y.compact
    (i ≫ π) hπ ht (L.pull i) (Fibrewise.precompose hf i)
  have hg' := (generatesPull _ _ _ _ _).mp (hg ⟨⊤,isAffineOpen_top _⟩)
  rw [Category.id_comp,Category.id_comp] at hg'
  have hr : Set.range i = support E := by
    rw [show i = I.subschemeι from rfl,Scheme.IdealSheafData.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal C
  exact ⟨_,i,n,inferInstance,hr,hn',hg'⟩

theorem generatedOfEqualDimension [IsAlgClosed k] {p : ℕ} [CharP k p] (hchar : p.Prime)
    (ih : ConnectedCase k d) [IsAffine Y.S] (hx : IsNormal X.S) (hp : ProjectiveOver π)
    (hs : Function.Surjective π) (hd : topologicalKrullDim X.S ≤ (d+1 : ℕ))
    (he : topologicalKrullDim X.S = topologicalKrullDim Y.S)
    (hf : ∀ y, Fibrewise π L y) : SemiPull π L (𝟙 X.S) := by
  obtain ⟨D,hD,hL⟩ := L.exists_presentation
  have hn := Fibrewise.nef hx hp hD hL hf
  obtain ⟨A,hA,_⟩ := Session1.effectiveAmple hx hp
  obtain ⟨J,t,hJ,hAJ⟩ := principalBoundOfEqualDimension π hp hs he hx (A-D)
  let E := J-(A-D)
  have hE : Cartier E := by
    have hC : Cartier J := fun x => ⟨⊤,t,trivial,hJ.1,fun P _ => hJ.2 P⟩
    unfold E
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact cartier_add hC (cartier_neg (cartier_add hA.1 (cartier_neg hD)))
  have hample : Ample π (D-E) := by
    rw [show D-E = A + -J by unfold E; abel]
    exact ampleOfCartier (ampleAddPrincipal hA (show Principal (-J) t⁻¹ by
      simpa using Comparison.principalZPow hJ (-1)))
  obtain ⟨T,i,n,hi,hr,hn',hg⟩ := supportGeneration ih hp hd hf E
  have hg' := generatedOnOfLine hx hr (m := 1) one_pos
    (D := D) (by simpa using hL) hn' hg
  exact semiPullOfSemiample hx hL (Comparison.frobeniusExtension hchar hx π hp inferInstance D E
    ⟨1,one_pos,by simpa using hD⟩ hn ⟨1,one_pos,by simpa using hE⟩ (sub_nonneg.mpr hAJ) hample hg')

end BCHM.BPF
end
