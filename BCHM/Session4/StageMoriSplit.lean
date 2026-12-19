module

public import BCHM.BasePointFreeStages
public import BCHM.Session4.StageOneComponent
public import BCHM.Adjunction
import BCHM.Session2.PencilNumericalLine
import BCHM.Session4.ExPullback
import BCHM.Session5.SteinBase
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}

private theorem finiteFibresOfFiniteClosed (f : X.S ⟶ Y.S) (h : ProjectiveOver f)
    (hf : ∀ y : Y.S, IsClosed ({y} : Set Y.S) → (f ⁻¹' {y}).Finite) :
    ∀ y : Y.S, (f ⁻¹' {y}).Finite := by
  have : IsProper f := isProper_of_isProjectiveMorphism _ h.1
  have : LocallyOfFiniteType Y.toSpec := locallyOfFiniteTypeOfVariety Y
  have : JacobsonSpace Y.S := LocallyOfFiniteType.jacobsonSpace Y.toSpec
  let S := {y : Y.S | ∃ O : Y.S.Opens, y ∈ O ∧ AlgebraicGeometry.IsFinite (f ∣_ O)}
  have hS : IsOpen S := isOpen_iff_forall_mem_open.mpr fun y ⟨O,hy,hO⟩ =>
    ⟨O,fun z hz => ⟨O,hz,hO⟩,O.isOpen,hy⟩
  have hmem (y : Y.S) : y ∈ S := by
    by_contra hy
    obtain ⟨z,hz,hzc⟩ := nonempty_inter_closedPoints ⟨y,hy⟩ hS.isClosed_compl.isLocallyClosed
    exact hz (exists_isFinite_morphismRestrict_of_finite_preimage_singleton f z (hf z hzc))
  intro y
  obtain ⟨O,hy,hO⟩ := hmem y
  let : AlgebraicGeometry.IsFinite (f ∣_ O) := hO
  apply (((f ∣_ O).finite_preimage_singleton ⟨y,hy⟩).image (f ⁻¹ᵁ O).ι).subset
  intro x hx
  change f x = y at hx
  let x' : f ⁻¹ᵁ O := ⟨x,by change f x ∈ O; rwa [hx]⟩
  exact ⟨x',Subtype.ext ((morphismRestrict_base_coe f O x').trans hx),rfl⟩

theorem finiteFibresAwayFromAmplePrime (r : X.S ⟶ Y.S) (hc : ProjectiveOver r)
    (hx : IsNormal X.S) (P Q : Prime X) (hPq : QCartier P.divisor)
    (hP : Ample r P.divisor) (hdis : Disjoint P.locus Q.locus) :
    ∀ y : Y.S, (Q.locus ∩ r ⁻¹' {y}).Finite := by
  obtain ⟨N,hν,hN,_⟩ := normalizeComponent Q
  let : AlgebraicGeometry.IsFinite N.n.f := N.finite
  let : IsClosedImmersion N.i := N.closed
  let : AlgebraicGeometry.IsFinite N.ν := by unfold PrimeNormalization.ν; infer_instance
  let f := N.ν ≫ r
  have hproj : ProjectiveOver f := ⟨IsProjectiveMorphism.comp
    hν.1 hc.1,
    by dsimp [f]; rw [Category.assoc,hc.2,hν.2]⟩
  have hfin : ∀ y, (f ⁻¹' {y}).Finite := by
    apply finiteFibresOfFiniteClosed f hproj
    intro y hy
    apply NV.finiteFibreNoCurve hproj y hy
    intro C hC
    have hn : ∃ x z, (C.f ≫ N.ν) x ≠ (C.f ≫ N.ν) z := by
      by_contra! hn
      obtain ⟨c⟩ := (show Nonempty C.T.S from inferInstance)
      have hs : Set.range C.f ⊆ N.ν ⁻¹' {N.ν (C.f c)} := by
        rintro _ ⟨x,rfl⟩
        exact hn x c
      have hirr : IsIrreducible (Set.range C.f) := by
        rw [← Set.image_univ]
        exact (IrreducibleSpace.isIrreducible_univ _).image _ C.f.continuous.continuousOn
      have hd := (N.ν.isDiscrete_preimage_singleton (N.ν (C.f c))).mono hs
      obtain ⟨x,z,hxz⟩ := C.nonconstant
      exact hxz (hd.subsingleton_of_isPreirreducible hirr.2
        (Set.mem_range_self x) (Set.mem_range_self z))
    let E : Curve X := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ N.ν,
      by rw [Category.assoc,hν.2,C.overK],hn⟩
    have hv : E.Vertical r := fun x z => (hC x).trans (hC z).symm
    have hs : Set.range (⇑E.f) ⊆ Q.locus := by
      rw [← hN]
      rintro _ ⟨x,rfl⟩
      exact ⟨C.f x,rfl⟩
    have he : 0 ≤ P.divisor := by
      intro Q
      simp only [Prime.divisor,Finsupp.zero_apply,Finsupp.single_apply]
      split <;> simp
    have hf : support P.divisor = P.locus := by simp [support,Prime.divisor]
    have hdis' : Disjoint (Set.range (⇑E.f)) (support P.divisor) := by
      rw [hf]
      exact hdis.symm.mono_left hs
    have hdeg := degreeEffectiveOffSupport hx E hPq he hdis'
    exact (NV.amplePositiveDegree hx E hP hv).ne' hdeg
  intro y
  apply ((hfin y).image N.ν).subset
  rintro x ⟨hx,hy⟩
  obtain ⟨z,rfl⟩ := hN.symm ▸ hx
  exact ⟨z,hy,rfl⟩

theorem moriOtherPrime (r : X.S ⟶ Y.S) (hc : ProjectiveOver r)
    (hx₀ : IsNormal X.S) {B : Divisor X} (P : Prime X) (hP : B P = 1)
    (hPq : QCartier P.divisor) (hPa : Ample r P.divisor)
    (F G : Set X.S) (hF : IsClosed F) (hG : IsClosed G) (hFG : Disjoint F G)
    (hFn : F.Nonempty) (hGn : G.Nonempty) (hcov : F ∪ G = FloorLocus B) :
    ∃ Q : Prime X, B Q = 1 ∧ Disjoint P.locus Q.locus ∧
      ∀ y : Y.S, (Q.locus ∩ r ⁻¹' {y}).Finite := by
  have hir (Q : Prime X) (hQ : B Q = 1) : Q.locus ⊆ F ∨ Q.locus ⊆ G := by
    have hQirr : IsIrreducible Q.locus := isIrreducible_singleton.closure
    apply isPreirreducible_iff_isClosed_union_isClosed.mp hQirr.2 F G hF hG
    rw [hcov]
    exact fun x hx => Set.mem_iUnion₂.mpr ⟨Q,hQ,hx⟩
  have other (A C : Set X.S) (hA : P.locus ⊆ A) (hn : C.Nonempty)
      (hd : Disjoint A C) (hAC : A = F ∨ A = G) (hCC : C ⊆ FloorLocus B) :
      ∃ Q : Prime X, B Q = 1 ∧ Disjoint P.locus Q.locus ∧
        ∀ y : Y.S, (Q.locus ∩ r ⁻¹' {y}).Finite := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨Q,hQ,hxQ⟩ := Set.mem_iUnion₂.mp (hCC hx)
    have hQdis : Disjoint P.locus Q.locus := by
      rcases hAC with rfl|rfl
      · rcases hir Q hQ with hq|hq
        · exact (Set.disjoint_left.mp hd (hq hxQ) hx).elim
        · exact hFG.mono hA hq
      · rcases hir Q hQ with hq|hq
        · exact hFG.symm.mono hA hq
        · exact (Set.disjoint_left.mp hd (hq hxQ) hx).elim
    exact ⟨Q,hQ,hQdis,finiteFibresAwayFromAmplePrime r hc hx₀ P Q hPq hPa hQdis⟩
  rcases hir P hP with h|h
  · exact other F G h hGn hFG (.inl rfl) (hcov ▸ Set.subset_union_right)
  · exact other G F h hFn hFG.symm (.inr rfl) (hcov ▸ Set.subset_union_left)

private theorem primeOfUnitFloor {D : Divisor X} {P : Prime X} (hP : P.val ∈ FloorLocus D) :
    D P = 1 := by
  obtain ⟨Q,hQ,h⟩ := Set.mem_iUnion₂.mp hP
  have hle : P.val ≤ Q.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr h)
  have hPQ : P = Q := by
    apply Subtype.ext
    by_contra hne
    have hc := Order.coheight_strictAnti (lt_of_le_not_ge hle
      (fun hge => hne (((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle)).eq)))
      (show Order.coheight Q.val < ⊤ by simp [Q.property])
    simpa [P.property,Q.property] using hc
  rw [hPQ]
  exact hQ

set_option maxHeartbeats 1000000 in
theorem ampleUnitPrimeAtMoriEndpoint (r : X.S ⟶ Y.S) (hc : Contraction r)
    (hx : IsNormal X.S) (hfac : QFactorial X) (hr : RankOne r)
    {K B C : Divisor X} (hD : Ample r (-(K+B))) (hC : 0 ≤ C)
    (hS : support C = FloorLocus B) (hrel : QRel r (K+B) (-C)) :
    ∃ P : Prime X, B P = 1 ∧ QCartier P.divisor ∧ Ample r P.divisor := by
  obtain ⟨T,hT⟩ := Comparison.PencilNumerical.vertical hr
  have hCR := realCartierOfFactorial hfac C
  have hDR := realCartierOfFactorial hfac (K+B)
  have hdeg := degreeEqQRel hx T hDR (by simpa only [neg_one_smul] using realSmul hCR (-1)) hrel hT
  have hpos := NV.amplePositiveDegree hx T hD hT
  rw [degreeNeg hx T hDR,hdeg,degreeNeg hx T hCR,neg_neg] at hpos
  have hs : C = ∑ P ∈ C.support, C P • P.divisor := by
    ext Q
    simp only [Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul,Prime.divisor,
      Finsupp.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
    split
    · rfl
    · exact Finsupp.notMem_support_iff.mp ‹_›
  have hsum : degree T C = ∑ P ∈ C.support, C P * degree T P.divisor := by
    conv_lhs => rw [hs,degree_sum hx T _ _ (fun P => realCartierOfFactorial hfac _)]
    exact Finset.sum_congr rfl (fun _ _ => degree_smul hx T (realCartierOfFactorial hfac _) _)
  obtain ⟨P,hP,hPpos⟩ : ∃ P ∈ C.support, 0 < degree T P.divisor := by
    by_contra! hno
    rw [hsum] at hpos
    exact hpos.not_ge (Finset.sum_nonpos
      (fun P hP => mul_nonpos_of_nonneg_of_nonpos (hC P) (hno P hP)))
  have hPb : B P = 1 := primeOfUnitFloor (hS ▸ (Set.mem_iUnion₂.mpr
    ⟨P,hP,subset_closure (Set.mem_singleton P.val)⟩ : P.val ∈ support C))
  have hPq : QCartier P.divisor := hfac _ (fun Q => by
    by_cases h : P = Q
    · exact ⟨1,by simp [Prime.divisor,h]⟩
    · exact ⟨0,by simp [Prime.divisor,h]⟩)
  have hPr := realCartierOfFactorial hfac P.divisor
  exact ⟨P,hPb,hPq,Comparison.PencilNumerical.ample hx hc.1 hr hT hPr hPpos⟩

end BCHM.BPF
end
