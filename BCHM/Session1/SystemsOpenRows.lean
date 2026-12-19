module

public import BCHM.Session1.SystemsNear
public import BCHM.Session1.SystemsUnit
import BCHM.Session1.SystemsGap
import BCHM.Session3.OpenModel
import BCHM.Session3.FlipOpen
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session4.FibreDimensions
import BCHM.Foundations
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective


/-! Shrink to a neighbourhood of the generic point of the chosen base
divisor. Every prescribed relation is then a rational twist. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Marked
open Session3.Open
variable {k : Type u} [Field k] {X U Y V : Variety k}
    {g : Y.S ⟶ V.S} {f : X.S ⟶ U.S} {i : X.S ⟶ Y.S} {j : U.S ⟶ V.S}
    {S : Prime Y} {D : Prime V} {K B : Divisor Y}

theorem openDim (i : X.S ⟶ Y.S) [IsOpenImmersion i] :
    topologicalKrullDim X.S = topologicalKrullDim Y.S := by
  have := Y.locallyFiniteType
  exact i.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.trans
    (topologicalKrullDim_eq_of_isOpen k Y.S Y.toSpec _ i.isOpenEmbedding.isOpen_range
      (Set.range_nonempty i)).symm

theorem normalOpen (i : X.S ⟶ Y.S) [IsOpenImmersion i] (hy : IsNormal Y.S) :
    IsNormal X.S := by
  apply (isNormal_iff_stalk_normal _).mpr
  intro x
  let e := (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv
  have : IsDomain (X.S.presheaf.stalk x) :=
    Function.Injective.isDomain e.symm e.symm.injective
  exact ⟨inferInstance,@IsIntegrallyClosed.of_equiv _ _ _ _ e (hy.stalk_normal _)⟩

theorem openLC [IsAlgClosed k] (i : X.S ⟶ Y.S) [IsOpenImmersion i]
    (hi : i ≫ Y.toSpec = X.toSpec) (hq : QFactorial Y)
    (h : LC K B) : LC (divisor i K) (divisor i B) := by
  refine ⟨fun P => h.1 (prime i P),
    ⟨normalOpen i h.2.1.1,canonical i hi h.2.1.2.1,realCartierOfFactorial (factorial i hq) _⟩,
    fun T ht a E => ?_⟩
  obtain ⟨W,b,j,hw,hj,he⟩ := extend i hi a ht
  obtain ⟨d,hd,hd'⟩ := h.2.2 W hw b (prime j E)
  exact ⟨d,discrepancy a b i j hi he hd,hd'⟩

theorem openTwist [IsOpenImmersion i] (hx : IsNormal X.S) (hf : Contraction f)
    (he : i ≫ g = f ≫ j) (h : B ∈ rationalTwists g) :
    divisor i B ∈ rationalTwists f := by
  have := dominant i
  obtain ⟨m,hm,_,ι,W,t,hcov,ht,_⟩ := h
  refine ⟨m,hm,Meeting.twistOfLocal hf hx ?_⟩
  intro z
  obtain ⟨l,hl⟩ := Opens.mem_iSup.mp (show j z ∈ iSup W by rw [hcov];trivial)
  refine ⟨j ⁻¹ᵁ W l,dominantFunctionFieldMap i (t l),hl,
    (map_ne_zero _).mpr (ht l).1,fun Q hQ => ?_⟩
  have hh : (prime i Q).val ∈ g ⁻¹ᵁ W l := by
    change (i ≫ g) Q.val ∈ W l
    rw [he]; exact hQ
  rw [Finsupp.smul_apply,coeff,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
  have hb := (ht l).2 _ hh
  rw [Finsupp.smul_apply] at hb
  exact hb

theorem horizontalMeets (hg : Contraction g) (hD : g ⁻¹' D.locus = S.locus)
    {Q : Prime Y} (hQ : Horizontal g Q) :
    ∃ y : Y.S, y ∈ S.locus ∧ g y = g S.val ∧ y ∈ Q.locus := by
  have := isProper_of_isProjectiveMorphism _ hg.1.1
  have hc := g.isClosedMap Q.locus isClosed_closure
  have hη : genericPoint V.S ∈ g '' Q.locus :=
    ⟨Q.val,subset_closure (Set.mem_singleton _),hQ⟩
  have hh := (genericPoint_specializes (g S.val)).mem_closed hc hη
  obtain ⟨y,hy,he⟩ := hh
  refine ⟨y,?_,he,hy⟩
  rw [← hD,Set.mem_preimage,he,(verticalPoint hg hD).1]
  exact subset_closure (Set.mem_singleton _)


variable {p d m : ℕ} {ls : ℕ → ℚ} {e : ℕ → ℕ → ℚ} {R : Fin m → Divisor Y}

set_option maxHeartbeats 1500000 in
theorem shrinkRows [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hr : max 5 (d+1) < p) (hd : topologicalKrullDim Y.S ≤ (↑(d+1 : ℕ)))
    (ht : Triangular ls e) (hpos : ∀ i, 0 < ls i) (hm : 0 < m)
    (hg : Contraction g) (hlt : topologicalKrullDim V.S < topologicalKrullDim Y.S)
    (hq : QFactorial Y) (hl : LC K B) (hB : RationalDiv B)
    (hR : ∀ i, 0 ≤ R i ∧ RationalDiv (R i) ∧
      NearTwist g D (R i - (ls i.val : ℝ) • (-(K+B))) ∧ LC K (B+row e i R))
    (hfr : Fractions B (-(K+B)) R)
    (hD : g ⁻¹' D.locus = S.locus) (hS : B S = 1)
    (hQ : ∃ (i : Fin m) (Q : Prime Y), Horizontal g Q ∧ 0 < R i Q) :
    DivisorRows.{u} p d m ls e := by
  choose W A hW hA he using fun i => (hR i).2.2.1
  let O : V.S.Opens := ⟨⋂ i, (W i : Set V.S),isOpen_iInter_of_finite fun i => (W i).isOpen⟩
  have hO : D.val ∈ O := Set.mem_iInter.mpr hW
  have hs : S.val ∈ g ⁻¹ᵁ O := show g S.val ∈ O by rwa [(verticalPoint hg hD).1]
  let U := openPart V O ⟨_,hO⟩
  let X := openPart Y (g ⁻¹ᵁ O) ⟨_,hs⟩
  let i : X.S ⟶ Y.S := (g ⁻¹ᵁ O).ι
  let j : U.S ⟶ V.S := O.ι
  let f : X.S ⟶ U.S := g ∣_ O
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (g ⁻¹ᵁ O).ι)
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion O.ι)
  have hf : Contraction f := contractionOpen hg O ⟨_,hO⟩ ⟨_,hs⟩
  have hcomm : i ≫ g = f ≫ j := (morphismRestrict_ι g O).symm
  have hdim : topologicalKrullDim U.S < topologicalKrullDim X.S := by
    rw [openDim j,openDim i]
    exact hlt
  have hX := normalOpen i hl.2.1.1
  have hqX := factorial i hq
  let z : X.S := ⟨S.val,hs⟩
  let P : Prime X := ⟨z,(coheight_eq_of_isOpenImmersion i (x := z)).symm.trans S.property⟩
  let L := divisor i K
  let C := divisor i B
  let F (r : Fin m) := divisor i (R r)
  have hl' : LC L C := openLC i rfl hq hl
  have hq' : QCartier (L+C) := by
    apply Gap.qWeil hqX
    intro Q
    obtain ⟨u,hu⟩ := integralCanonical hl.2.1.2.1 (prime i Q)
    obtain ⟨v,hv⟩ := hB (prime i Q)
    exact ⟨u+v,by simp [L,C,hu,hv]⟩
  refine unitRows hp hr ((openDim i).le.trans hd) ht hpos hm hf hl' hq' (R := F)
    (fun r => ⟨fun Q => (hR r).1 (prime i Q),Gap.qWeil hqX
      (fun Q => (hR r).2.1 (prime i Q)),?_,?_⟩) ?_ (P := P) ⟨hS,Or.inr ⟨hdim,?_,?_⟩⟩
  · have hh : F r - (ls r.val : ℝ) • (-(L+C)) = divisor i (A r) := by
      ext Q
      have hi : g (i Q.val) ∈ O := Q.val.property
      have hv := he r (prime i Q) (Set.mem_iInter.mp hi r)
      simpa [F,C,L,Finsupp.smul_apply] using hv
    change _ ∈ rationalTwists f
    rw [hh]
    exact openTwist hX hf hcomm (hA r)
  · have hh : C + row e r F = divisor i (B + row e r R) := by
      ext Q
      simp only [C,F,row_eq,Finsupp.add_apply,coeff,Finset.sum_apply',Finsupp.smul_apply]
    rw [hh]
    exact openLC i rfl hq (hR r).2.2.2
  · intro n z Q
    simpa only [C,L,F,Finsupp.add_apply,coeff,Finset.sum_apply',Finsupp.smul_apply,
      Finsupp.neg_apply] using hfr n z (prime i Q)
  · intro h
    apply (verticalPoint hg hD).2
    change (i ≫ g) P.val = genericPoint V.S
    rw [hcomm,Scheme.Hom.comp_apply,show f P.val = _ from h,genericPoint_eq_of_isOpenImmersion]
  obtain ⟨r,Q,hQ,hpos⟩ := hQ
  obtain ⟨y,hy,hy',hyQ⟩ := horizontalMeets hg hD hQ
  have hy'': y ∈ g ⁻¹ᵁ O := show g y ∈ O by rw [hy'];exact hs
  let x : X.S := ⟨y,hy''⟩
  have hQ' : Q.val ∈ g ⁻¹ᵁ O := (specializes_iff_mem_closure.mpr hyQ).mem_open
    (g ⁻¹ᵁ O).isOpen hy''
  let w : X.S := ⟨Q.val,hQ'⟩
  let Q' : Prime X := ⟨w,(coheight_eq_of_isOpenImmersion i (x := w)).symm.trans Q.property⟩
  refine ⟨r,x,specializes_iff_mem_closure.mp (i.isOpenEmbedding.isInducing.specializes_iff.mp
    (specializes_iff_mem_closure.mpr hy)),?_,Set.mem_iUnion₂.mpr ⟨Q',Finsupp.mem_support_iff.mpr
    hpos.ne',specializes_iff_mem_closure.mp (i.isOpenEmbedding.isInducing.specializes_iff.mp
      (specializes_iff_mem_closure.mpr hyQ))⟩⟩
  apply j.isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,← hcomm]
  exact hy'

end BCHM.Bounded.Marked
end
