module

public import BCHM.BasePointFreeStages
import BCHM.Applications
import BCHM.Session4.StageIdeal
import BCHM.Session4.StageNefPull
import BCHM.Session4.RegularBlowup
import BCHM.Session2.ChartOpen
import BCHM.Session5.MovBases

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X U W T S : Variety k}
  {π : X.S ⟶ U.S} {K Δ L : Divisor X} {R : Quotient π L}

theorem surjectiveToBlowup (a : Modification T S) {f : W.S ⟶ T.S}
    (hf : ProjectiveOver f) (hs : Function.Surjective (f ≫ a.f)) : Function.Surjective f := by
  have := isProper_of_isProjectiveMorphism _ hf.1
  obtain ⟨V,hV,hiso⟩ := Resolution.iso_generic a
  have hη : a.f (genericPoint T.S) ∈ V := by rw [Comparison.Refinement.generic a]; exact hV
  obtain ⟨x,hx⟩ := hs (a.f (genericPoint T.S))
  let x' : (a.f ⁻¹ᵁ V).toScheme := ⟨f x,show a.f (f x) ∈ V from hx.symm ▸ hη⟩
  let η' : (a.f ⁻¹ᵁ V).toScheme := ⟨genericPoint T.S,hη⟩
  have he : (a.f ∣_ V) x' = (a.f ∣_ V) η' := by
    apply Subtype.ext
    rw [morphismRestrict_base_coe,morphismRestrict_base_coe]
    exact hx
  have hxη := congrArg Subtype.val ((a.f ∣_ V).homeomorph.injective he)
  intro y
  exact (genericPoint_specializes y).mem_closed f.isClosedMap.isClosed_range ⟨x,hxη⟩

theorem restrictsSmul {f : W.S ⟶ T.S} {D : Divisor T} {G : Divisor W}
    (h : Restricts f D G) (a : ℝ) : Restricts f (a • D) (a • G) := by
  obtain ⟨n,c,A,B,h,rfl,rfl⟩ := h
  exact ⟨n,fun i => a*c i,A,B,h,by simp [Finset.smul_sum,smul_smul],
    by simp [Finset.smul_sum,smul_smul]⟩

theorem mapDegSmul (hw : IsNormal W.S) (hx : IsNormal X.S) (C : Curve W)
    {g : C.T.S ⟶ X.S} (hg : g ≫ X.toSpec = C.T.toSpec)
    {D : Divisor X} (hD : RCartier D) (s : ℝ) :
    NV.mapDeg C g (s • D) = s * NV.mapDeg C g D := by
  by_cases hn : ∃ x y, g x ≠ g y
  · let B : Curve X := {C with f := g, overK := hg, nonconstant := hn}
    exact degree_smul hx B hD s
  · push Not at hn
    rw [NV.mapDegVertical hw C hn (realSmul hD s),NV.mapDegVertical hw C hn hD,mul_zero]

theorem mapDegPrincipal (hw : IsNormal W.S) (hx : IsNormal X.S) (C : Curve W)
    {g : C.T.S ⟶ X.S} (hg : g ≫ X.toSpec = C.T.toSpec)
    {D : Divisor X} {s : X.F} (hD : Principal D s) : NV.mapDeg C g D = 0 := by
  by_cases hn : ∃ x y, g x ≠ g y
  · let B : Curve X := {C with f := g, overK := hg, nonconstant := hn}
    exact degreePrincipal hx B hD
  · push Not at hn
    exact NV.mapDegVertical hw C hn (realCartier (NV.principalCartier hD))

theorem thresholdAmpleProof (h : ReducedSetting π K Δ L)
    (Y : FibreResolution K Δ R) (M : Divisor Y.W) (hm : PullsTo Y.a L M)
    (H : Divisor R.Y) (ha : AmpleCartier R.v H) (hb : BaseJets R H) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Ample (Y.a.f ≫ π) (Y.A + m • M - Y.G - (Y.c : ℝ) • Y.Z) := by
  obtain ⟨_,hc,_,hk,_,_,hL,_⟩ := h
  have hx := hk.1.1
  have hw := Resolution.normal_of_regular (X := Y.W) Y.smooth
  have hY := R.contraction.2.1
  have hi : (PointIdeal R).comap Y.g = R.I.comap Y.a.f := by
    rw [← Y.comm.2, Scheme.IdealSheafData.comap_comp,PointIdeal,← R.fibre,
      ← Scheme.IdealSheafData.comap_comp,Y.comm.1]
  have hη : genericPoint R.Y.S ∉ (PointIdeal R).support := by
    intro hη
    have htop : (PointIdeal R).support = ⊤ := by
      apply top_unique
      exact fun z _ => (genericPoint_specializes z).mem_closed (PointIdeal R).support.isClosed hη
    have hh := (idealSupport hw Y.principalized).2
    rw [← hi,Scheme.IdealSheafData.support_comap,htop] at hh
    exact genericOutside Y.Z (hh.symm ▸ (show genericPoint Y.W.S ∈ Y.g ⁻¹' (Set.univ : Set R.Y.S) from trivial))
  obtain ⟨T,a,ha',_⟩ := Applications.blowupModification (PointIdeal R) hη
  have ht := normalPointBlowup R a ha'
  have hInv (x : Y.W.S) : InvertibleAt ((PointIdeal R).comap Y.g) x := by
    rw [hi]
    obtain ⟨A,hx,t,he,ht⟩ := Y.principalized x
    have : Nonempty A.val := ⟨⟨x,hx⟩⟩
    have : IsDomain Γ(Y.W.S,A.val) := IsIntegral.component_integral _
    refine ⟨A,hx,t,mem_nonZeroDivisors_iff_ne_zero.mpr ?_,he⟩
    exact fun hz => ht.1 (by rw [hz,map_zero,map_zero])
  obtain ⟨f,hf,_⟩ := ha'.2 Y.W.S Y.g hInv
  have hg : ProjectiveOver Y.g := Y.comm.2 ▸
    (show ProjectiveOver (Y.b.f ≫ R.b) from
      ⟨IsProjectiveMorphism.comp Y.b.projective.1 R.contraction.1.1,
        by rw [Category.assoc,R.contraction.1.2,Y.b.projective.2]⟩)
  have : IsProper a.f := isProper_of_isProjectiveMorphism _ a.projective.1
  have hfp : ProjectiveOver f := ⟨IsProjectiveMorphism.of_comp f a.f (hf.symm ▸ hg.1),
    by rw [← a.projective.2,← Category.assoc,hf,hg.2]⟩
  have hs : Function.Surjective f := surjectiveToBlowup a hfp
    (hf.symm ▸ (Y.comm.2 ▸ R.contraction.2.2.1.comp (Resolution.surjective Y.b)))
  have hcomp : f ≫ a.f ≫ R.v = Y.a.f ≫ π := by
    rw [← Category.assoc,hf,← Y.comm.2,Category.assoc,← R.comm,← Category.assoc,Y.comm.1]
  have hpw : ProjectiveOver (Y.a.f ≫ π) := ⟨IsProjectiveMorphism.comp Y.a.projective.1 hc.1.1,
    by rw [Category.assoc,hc.1.2,Y.a.projective.2]⟩
  have hpt : ProjectiveOver (a.f ≫ R.v) := ⟨IsProjectiveMorphism.comp a.projective.1 R.projective.1,
    by rw [Category.assoc,R.projective.2,a.projective.2]⟩
  obtain ⟨E,hE⟩ := idealDivisorExists _ ha'.1
  obtain ⟨P',hP',hP'r,_⟩ := pullbackExists hY ht a R.P R.nef.1
  obtain ⟨H',hH',hH'r,_⟩ := pullbackExists hY ht a H (realCartier ha.1)
  obtain ⟨P₀,hP₀r,hP₀⟩ := NV.properExists hs ht hP'r
  obtain ⟨H₀,hH₀r,hH₀⟩ := NV.properExists hs ht hH'r
  have hP₀' := NV.properToRestricts hs ht hP₀
  have hH₀' := NV.properToRestricts hs ht hH₀
  have hZ' : IdealDivisor (((PointIdeal R).comap a.f).comap f) Y.Z := by
    rw [← Scheme.IdealSheafData.comap_comp,hf,hi]
    exact Y.principalized
  have hEr := realCartier (cartierOfIdealDivisor hE)
  have hZr := realCartier (cartierOfIdealDivisor hZ')
  have hEZ : Restricts f E Y.Z :=
    ⟨1,fun _ => 1,fun _ => E,fun _ => Y.Z,fun _ => restrictIdealDivisor f hs ht hE hZ',by simp,by simp⟩
  obtain ⟨D,hD,m,J,hm0,hJ,s,hJlin⟩ := R.desc
  obtain ⟨B,hB,_,_⟩ := pullbackExists R.normal hw Y.b D (pullRCartier R.a hx R.normal hL.1 hD)
  have hMB : M = B := samePullback Y.a hx hw hL.1 hm
    (pullbackComposite R.a Y.b Y.a Y.comm.1 hx R.normal hw _ _ _ hL.1 hD hB)
  have hDr := pullRCartier R.a hx R.normal hL.1 hD
  have hJr := realCartier hJ.2.1
  have hgdeg (C : Curve Y.W) : degree C M = degree C P₀ := by
    let u := C.f ≫ Y.b.f
    have hu : u ≫ R.W.toSpec = C.T.toSpec := by
      dsimp [u]; rw [Category.assoc,Y.b.projective.2,C.overK]
    have hl := mapDegPrincipal hw R.normal C hu hJlin
    rw [← Nat.cast_smul_eq_nsmul ℝ,sub_eq_add_neg,← neg_one_smul ℝ J,
      NV.mapDegLinear hw R.normal C hu (realSmul hDr _) hJr,
      mapDegSmul hw R.normal C hu hDr,neg_one_mul] at hl
    have hJP := NV.mapDegRestriction hw R.normal hY C hu R.contraction.1.2
      (show Restricts R.b (m • R.P) J from
        ⟨1,fun _ => 1,fun _ => m • R.P,fun _ => J,fun _ => hJ,by simp,by simp⟩)
    have hu' : (u ≫ R.b) ≫ R.Y.toSpec = C.T.toSpec := by
      rw [Category.assoc,R.contraction.1.2,hu]
    rw [← Nat.cast_smul_eq_nsmul ℝ,mapDegSmul hw hY C hu' R.nef.1] at hJP
    have hMPP := NV.mapDegPull hw hw R.normal C C.overK hDr hB
    have hPG := NV.mapDegRestriction hw hw ht C C.overK hfp.2 hP₀'
    have hPZ := NV.mapDegPull hw ht hY C (by rw [Category.assoc,hfp.2,C.overK]) R.nef.1 hP'
    rw [Category.assoc,hf,← Y.comm.2,← Category.assoc] at hPZ
    change degree C P₀ = _ at hPG
    change degree C B = NV.mapDeg C u D at hMPP
    rw [← hMB] at hMPP
    rw [← hMPP,hJP,← hPZ,← hPG,← sub_eq_add_neg,← mul_sub] at hl
    exact sub_eq_zero.mp ((mul_eq_zero.mp hl).resolve_left (Nat.cast_ne_zero.mpr hm0.ne'))
  obtain ⟨ε,hε,hsmall⟩ := ampleOpen _ hpw hw _ _ Y.small.2.2 hH₀r
  obtain ⟨δ,hδ,hδε⟩ := exists_rat_btwn hε
  have hbase : Ample (Y.a.f ≫ π) ((Y.A-Y.G) - (δ : ℝ) • H₀) := by
    have he : |-(δ : ℝ)| < ε := by rw [abs_neg,abs_of_pos hδ]; exact hδε
    simpa [sub_eq_add_neg,neg_smul] using hsmall (-(δ : ℝ)) he
  obtain ⟨n,hn⟩ := hb Y.c δ Y.positive.1 (by exact_mod_cast hδ) T a ha' E P' H' hE hP' hH'
  refine ⟨n,fun j hj => ?_⟩
  have hsum := restrictLinear (restrictsSmul hP₀' (j : ℝ)) hH₀' (δ : ℝ)
  have hr :
      Restricts f (j • P' + (δ : ℝ) • H' - (Y.c : ℝ) • E)
        (j • P₀ + (δ : ℝ) • H₀ - (Y.c : ℝ) • Y.Z) := by
    simpa only [Nat.cast_smul_eq_nsmul ℝ,neg_smul,sub_eq_add_neg] using
      restrictLinear hsum hEZ (-(Y.c : ℝ))
  have hnew : Nef (Y.a.f ≫ π) (j • P₀ + (δ : ℝ) • H₀ - (Y.c : ℝ) • Y.Z) :=
    hcomp ▸ nefOfActualRestriction hfp.2 ht hw hpt (hcomp.symm ▸ hpw) (hn j hj) hr
  have hMr := pullRCartier Y.a hx hw hL.1 hm
  have hN : Nef (Y.a.f ≫ π) (j • M + (δ : ℝ) • H₀ - (Y.c : ℝ) • Y.Z) := by
    have hJr : RCartier (j • M) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]; exact realSmul hMr _
    have hPjr : RCartier (j • P₀) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]; exact realSmul hP₀r _
    apply (nefCurveCriterion _ hpw hw _ (realSub (realAdd hJr (realSmul hH₀r _)) (realSmul hZr _))).mpr
    intro C hC
    have hdeg := (nefCurveCriterion _ hpw hw _ hnew.1).mp hnew C hC
    rw [degreeSub hw C (realAdd hPjr (realSmul hH₀r _)) (realSmul hZr _),
      linearDegree hw C _ _ _ hPjr hH₀r,← Nat.cast_smul_eq_nsmul ℝ,degree_smul hw C hP₀r] at hdeg
    rw [degreeSub hw C (realAdd hJr (realSmul hH₀r _)) (realSmul hZr _),
      linearDegree hw C _ _ _ hJr hH₀r,← Nat.cast_smul_eq_nsmul ℝ,degree_smul hw C hMr,hgdeg C]
    exact hdeg
  have hfin := ampleAddNef _ hpw hw _ _ hbase hN
  have he : (Y.A-Y.G-(δ : ℝ) • H₀) + (j • M+(δ : ℝ) • H₀-(Y.c : ℝ) • Y.Z) =
      Y.A+j • M-Y.G-(Y.c : ℝ) • Y.Z := by abel
  exact he ▸ hfin

-- @supports bpf:fibrePlace bpf:replace
-- @proof bpf:thresholdAmple | 10061 | hard
/-- The point blowup estimate absorbs the prescribed threshold times
the whole principalized fibre for every sufficiently large weight. -/
theorem thresholdAmple [IsAlgClosed k] (h : ReducedSetting π K Δ L)
    (Y : FibreResolution K Δ R) (M : Divisor Y.W) (hm : PullsTo Y.a L M)
    (H : Divisor R.Y) (ha : AmpleCartier R.v H) (hb : BaseJets R H) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Ample (Y.a.f ≫ π) (Y.A + m • M - Y.G - (Y.c : ℝ) • Y.Z) := by
  exact thresholdAmpleProof h Y M hm H ha hb

end BCHM.BPF
end
