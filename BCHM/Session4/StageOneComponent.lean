module

public import BCHM.Session4.InductionBound
public import BCHM.BasePointFreeStages
public import BCHM.Session4.StageLineRestriction
import BCHM.Session4.DirRepresentative
import BCHM.Session4.LocalSemi
import BCHM.Session4.StageEquivalence
import BCHM.Session4.AdjointPush
import BCHM.Session5.MovMulti
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
import BCHM.Session2.Lower
import BCHM.Session5.Principal
import BCHM.Session5.Ample
import BCHM.Session5.MovNef
import Mathlib.Tactic.Module

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}
    {π : X.S ⟶ U.S} {K Δ L : Divisor X}

theorem normalizeComponent (E : Prime X) :
    ∃ N : PrimeNormalization E, ProjectiveOver N.ν ∧ Set.range N.ν = E.locus ∧
      topologicalKrullDim X.S = topologicalKrullDim N.T.S + 1 := by
  obtain ⟨R,i,hi,hc,he⟩ := NV.pointClosure E.val
  obtain ⟨T,n,hn,hf⟩ := Resolution.normalization R
  let N : PrimeNormalization E := ⟨R,T,i,hc,hi.2,he,n,hf,hn⟩
  have hh : ProjectiveOver N.ν :=
    ⟨IsProjectiveMorphism.comp n.projective.1 hi.1,
      by rw [PrimeNormalization.ν,Category.assoc,hi.2,n.projective.2]⟩
  refine ⟨N,hh,?_,?_⟩
  · change Set.range (n.f ≫ i) = E.locus
    rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,Set.range_eq_univ.mpr
      (Resolution.surjective n),Set.image_univ]
    exact he
  · have hdim : topologicalKrullDim R.S = topologicalKrullDim (closure {E.val}) :=
      (i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr he)).isHomeomorph.topologicalKrullDim_eq
    change topologicalKrullDim X.S = topologicalKrullDim T.S + 1
    rw [dimensionOfModification n,hdim,Session4.dimensionAt X E.val,E.property,WithBot.coe_one]


theorem restrictAsReal {f : Y.S ⟶ X.S} {D : Divisor X} {G : Divisor Y}
    (h : RestrictsCartier f D G) : Restricts f D G :=
  ⟨1,1,fun _ => D,fun _ => G,fun _ => h,by simp,by simp⟩

theorem restrictMarginAmple (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (f : Y.S ⟶ X.S) [IsAffineHom f] (hf : ProjectiveOver f) (hy : IsNormal Y.S)
    {D : Divisor X} {G : Divisor Y} (hA : Ample π D) (hD : Restricts f D G)
    (hG : RCartier G) : Ample (f ≫ π) G := by
  obtain ⟨H,hH,hha⟩ := Directed.ample_finite hx hy f hA
  have hh := ampleReal hha
  have hproj : ProjectiveOver (f ≫ π) :=
    ⟨IsProjectiveMorphism.comp hf.1 hπ.1,by rw [Category.assoc,hπ.2,hf.2]⟩
  apply (ampleConeCriterion _ hproj hy _ hG).mpr
  intro α hα hne
  obtain ⟨β,_,hp⟩ := push_exists hx hy hf hα
  have he : α G = α H := (hp _ _ hD).trans (hp _ _ hH).symm
  rw [he]
  exact (ampleConeCriterion _ hproj hy _ hh).mp hha α hα hne

private theorem lowerToOneComponent (hπ : ProjectiveOver π) (hx : QFactorial X)
    (h : Dlt K Δ) (ha : Ample π (L - (K+Δ)))
    (P : Prime X) (hP : Δ P = 1) :
    ∃ D : Divisor X, Dlt K D ∧ Plt K D ∧ D P = 1 ∧ Ample π (L-(K+D)) := by
  let F := Δ - P.divisor
  have hF0 : F P = 0 := by simp [F,Prime.divisor,hP]
  have hF : 0 ≤ F := by
    intro Q
    by_cases he : Q = P
    · exact le_of_eq (by rw [Finsupp.zero_apply,he,hF0])
    simpa [F,Finsupp.sub_apply,Prime.divisor,Ne.symm he] using h.1.1 Q
  obtain ⟨ε,hε,ha'⟩ := ampleOpen π hπ h.1.2.1.1 _ F ha (realCartierOfFactorial hx F)
  let t := min 1 (ε/2)
  have ht : 0 < t := lt_min one_pos (half_pos hε)
  have ht1 : t ≤ 1 := min_le_left _ _
  let D := Δ - t • F
  have hDeq : D = P.divisor + (1-t) • F := by dsimp [D,F]; module
  have hD : 0 ≤ D := by
    rw [hDeq]
    exact add_nonneg (Comparison.primeEffective P) (smul_nonneg (sub_nonneg.mpr ht1) hF)
  have hd := Directed.dlt_lower h (realCartierOfFactorial hx (K+D)) hD
    (sub_le_self _ (smul_nonneg ht.le hF))
  have hDP : D P = 1 := by simp [D,Finsupp.sub_apply,Finsupp.smul_apply,hP,hF0]
  have hp := Comparison.Floors.single hd P (fun Q hQ => by
    have he : F Q = Δ Q := by simp [F,Finsupp.sub_apply,Prime.divisor,Ne.symm hQ]
    have hle := h.1.2.bound Q
    by_cases hB : Δ Q = 1
    · simp [D,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,he,hB,ht]
    exact (show D Q ≤ Δ Q from sub_le_self _ (smul_nonneg ht.le hF) Q).trans_lt
      (lt_of_le_of_ne hle hB))
  have hAmp := ha' t (by rw [abs_of_pos ht]; exact (min_le_right _ _).trans_lt (half_lt_self hε))
  have he : L-(K+D) = (L-(K+Δ)) + t • F := by dsimp only [D]; abel
  exact ⟨D,hd,hp,hDP,he.symm ▸ hAmp⟩

set_option maxHeartbeats 1800000 in
theorem oneComponentFromLowerDimension {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (lower : ∀ {T V : Variety k} {f : T.S ⟶ V.S} {A B N : Divisor T},
      topologicalKrullDim T.S < topologicalKrullDim X.S →
      InScope p T → ProjectiveOver f → Margin f A B N → SemiampleQ f N)
    (hin : InScope p X) (hfac : QFactorial X) (hπ : ProjectiveOver π)
    (h : Dlt K Δ) (hn : Nef π L) (hc : QCartier L)
    (ha : Ample π (L-(K+Δ))) (P : Prime X) (hP : Δ P = 1) :
    SemiOn π L P.locus := by
  obtain ⟨D,hd,hplt,hDP,hamp⟩ := lowerToOneComponent hπ hfac h ha P hP
  have hx := hd.1.2.1.1
  obtain ⟨N,hν,him,hdim⟩ := normalizeComponent P
  let f := N.ν ≫ π
  have hproj : ProjectiveOver f :=
    ⟨IsProjectiveMorphism.comp hν.1 hπ.1,by dsimp [f]; rw [Category.assoc,hπ.2,hν.2]⟩
  have hsmall : topologicalKrullDim N.T.S < topologicalKrullDim X.S := by
    obtain ⟨d,he⟩ := dimensionNatural N.T
    rw [hdim,he]
    exact_mod_cast Nat.lt_succ_self d
  have hD : P.divisor + (D-P.divisor) = D := by abel
  have hP0 : (D-P.divisor) P = 0 := by simp [Finsupp.sub_apply,Prime.divisor,hDP]
  obtain ⟨J,Θ,hDiff,_⟩ := lcAdjunction hp hin.inRange K (D-P.divisor) (hD.symm ▸ hd.1) hP0 N
  have hklt := (dltAdjunction hp hin.inRange K _ (hD.symm ▸ hd) hP0 hfac N J Θ hDiff).2.1
    (hD.symm ▸ hplt)
  obtain ⟨hun,hsur⟩ := unitNormalization hp hin.inRange K _ (hD.symm ▸ hd) hP0
    (hfac _ (Comparison.primeIntegral P)) N
  obtain ⟨_,K',hKK,_,hproper⟩ := hDiff
  rw [add_assoc,hD] at hproper
  obtain ⟨m,hm,hmL⟩ := hc
  obtain ⟨M,hM⟩ := restrictCartier_exists hx N.ν hmL
  obtain ⟨A,hA⟩ := lineOfCartier hx hmL
  let : AlgebraicGeometry.IsFinite N.n.f := N.finite
  let : IsClosedImmersion N.i := N.closed
  let : IsAffineHom N.ν := by unfold PrimeNormalization.ν; infer_instance
  let : UniversallyInjective N.n.f := hun
  have hNefScale (t : ℝ) (ht : 0 ≤ t) : Nef π (t • L) := by
    apply (nefCurveCriterion π hπ hx _ (realSmul hn.1 t)).mpr
    intro C hC
    rw [degree_smul hx C hn.1]
    exact mul_nonneg ht ((nefCurveCriterion π hπ hx L hn.1).mp hn C hC)
  have hmN : Nef π (m • L) := by
    simpa only [Nat.cast_smul_eq_nsmul ℝ] using hNefScale m (Nat.cast_nonneg m)
  have hnM := NV.nefOfRestriction hx N.normal hproj hπ N.ν rfl hmN (restrictAsReal hM)
  have hAm : Ample π (m • L-(K+D)) := by
    have he : m • L-(K+D) = (L-(K+D)) + ((m:ℝ)-1) • L := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      module
    rw [he]
    exact ampleAddNef π hπ hx _ _ hamp (hNefScale _ (sub_nonneg.mpr (by exact_mod_cast hm)))
  obtain ⟨s,hs⟩ := hKK
  have hrel : RelLinEq π (m • L-(K'+D)) (m • L-(K+D)) := by
    refine ⟨1,fun _ => -1,fun _ => K'-K,fun _ => principalTwist hs π,?_⟩
    simp only [Fin.sum_univ_one,neg_one_smul]
    abel
  have hAm' := ampleOfRealEquivalent hx hπ (realCartierOfFactorial hfac _) hAm hrel
  have hRes : Restricts N.ν (m • L-(K'+D)) (M-(J+Θ)) := by
    simpa only [neg_one_smul,← sub_eq_add_neg] using
      restrictLinear (restrictAsReal hM) (restrictProper hx hproper) (-1)
  have hAMP := restrictMarginAmple hπ hx N.ν hν N.normal hAm' hRes
    (realSub (realCartier hM.2.1) hklt.1.2.2)
  have hMargin : Margin f J Θ M := ⟨hklt,⟨1,one_pos,by simpa using hM.2.1⟩,hnM,
    1,one_pos,by simpa only [one_smul] using nefOfAmple hAMP,by simpa only [one_smul] using
      (show Big f (M-(J+Θ)) from ⟨_,hAMP,le_rfl⟩)⟩
  have hsemi := lower hsmall ⟨hin.1,hsmall.trans hin.2⟩ hproj hMargin
  obtain ⟨d,hpos,hgen⟩ := semiPullOfSemiample N.normal (hA.restrict hx hM) hsemi
  have hgen' : SemiPull (N.i ≫ π) (A.pull N.i) N.n.f := by
    refine ⟨d,hpos,fun V => ?_⟩
    apply (generatesPull A N.i N.n.f _ _).mpr
    have hv := hgen V
    rw [Category.id_comp,generatesPull,Category.id_comp] at hv
    simpa only [f,PrimeNormalization.ν,Category.assoc] using hv
  have hnconn : ConnectedOver N.n.f Set.univ := by
    intro F _ _ a
    have : UniversallyInjective (pullback.snd N.n.f a) := MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback _ _) hun
    have : Subsingleton ↥(CategoryTheory.Limits.pullback N.n.f a) :=
      (pullback.snd N.n.f a).injective.subsingleton
    exact Set.Subsingleton.isPreconnected (by simp only [Set.preimage_univ]; exact Set.subsingleton_of_subsingleton)
  have hp' : IsProper (N.i ≫ π) := by
    have : IsProper π := isProper_of_isProjectiveMorphism _ hπ.1
    infer_instance
  have hi := connectedDescentCompact hp U.toSpec (finiteTypeStructure U) U.compact
    (N.i ≫ π) hp' N.n.f inferInstance hsur hnconn (A.pull N.i) hgen'
  refine ⟨m,A,N.S.S,N.i,hm,hA,N.closed,inferInstance,N.image,?_⟩
  obtain ⟨b,hb,hg⟩ := hi
  refine ⟨b,hb,fun V => ?_⟩
  have hV := hg V
  simpa only [Category.id_comp,generatesPull] using hV

end BCHM.BPF
end
