module

public import BCHM.Session4.StageUnionLocal
public import BCHM.Session4.StageAffineSerre
public import BCHM.Session4.StageLineRestriction
public import BCHM.Session4.QuotientTwist
public import BCHM.Adjunction
import BCHM.Session1.FrameRelations
import BCHM.Session3.Weil
import BCHM.Session5.Vertices
import BCHM.Session5.AmpleSums
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.Frobenius
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session5 Scheme.IdealSheafData
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}
    {π : X.S ⟶ U.S} {L : Divisor X} {p : ℕ} [CharP k p]
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

private theorem varietyChar (X : Variety k) : IsInCharacteristic X.S p := by
  simpa only [map_natCast,map_zero] using congrArg
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop) (CharP.cast_eq_zero k p)

private theorem normalizationConnected {V : Prime X} (N : PrimeNormalization V)
    (hu : UniversallyInjective N.n.f) : ConnectedOver N.ν Set.univ := by
  have := N.closed
  have hν : UniversallyInjective N.ν :=
    MorphismProperty.comp_mem @UniversallyInjective N.n.f N.i hu inferInstance
  intro K _ _ a
  have : UniversallyInjective (pullback.snd N.ν a) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) hν
  have : Subsingleton (↥(pullback N.ν a)) :=
    (pullback.snd N.ν a).injective.subsingleton
  exact Set.Subsingleton.isPreconnected Set.subsingleton_of_subsingleton

/-- A new prime whose normalized restriction has ample Stein presentation
and connected overlap can be joined to an already semiample closed locus. -/
theorem semiOnSteinUnion (hp : p.Prime) (hx : IsNormal X.S)
    {Z : Set X.S} (hs : SemiOn π L Z) {V : Prime X}
    (N : PrimeNormalization V) (hν : ProjectiveOver N.ν) (him : Set.range N.ν = V.locus)
    (hu : UniversallyInjective N.n.f)
    {m : ℕ} (hm : 0 < m) {M : Divisor N.T} (hr : RestrictsCartier N.ν (m • L) M)
    {g : N.T.S ⟶ Y.S} (hst : Stein (N.ν ≫ π) M g) (hc : ConnectedOver g (N.ν ⁻¹' Z)) :
    SemiOn π L (V.locus ∪ Z) := by
  obtain ⟨k₀,R,T,f,hk,hR,hf,_,hz,n,hn,hgen⟩ := hs
  obtain ⟨hg,q,D,hq,hcomp,hD,hamp,hpull⟩ := hst
  have hy := hg.2.1
  obtain ⟨r,hr₀,hr'⟩ := hpull.exact
  obtain ⟨c,hc₀,hA⟩ := ampleMultiple (ratOfQC hD) hamp
  have hm' := restrict_nat hr (c*r)
  have hr'' := restrict_nat hr' c
  rw [smul_comm c r D,← mul_smul c r M] at hr''
  rw [← mul_smul (c*r) m L] at hm'
  obtain ⟨P,hP⟩ := lineOfCartier hx hm'.1
  obtain ⟨Q,hQ⟩ := lineOfCartier hy hr''.1
  have hframe : (P.pull N.ν).CommonFrame (Q.pull g) :=
    BranchComparison.common N.normal (hP.restrict hx hm') (hQ.restrict hy hr'')
  have hA' := natAmpleCartier hA hr₀
  have hz' : IsClosed Z := by rw [← hz]; exact f.isClosedMap.isClosed_range
  let A : Closeds X.S := ⟨Z,hz'⟩
  let B : Closeds X.S := ⟨V.locus,isClosed_closure⟩
  let I := vanishingIdeal A
  let J := vanishingIdeal (A ⊔ B)
  have hI : Set.range I.subschemeι = Z := range_subschemeι_vanishingIdeal _
  have hJ : Set.range J.subschemeι = Z ∪ V.locus := range_subschemeι_vanishingIdeal _
  have : IsProper N.ν := isProper_of_isProjectiveMorphism _ hν.1
  have : IsProper g := isProper_of_isProjectiveMorphism _ hg.1.1
  have : CompactSpace X.S := X.compact
  have : CompactSpace Y.S := Y.compact
  have : CompactSpace J.subscheme := QuasiCompact.compactSpace_of_compactSpace J.subschemeι
  have : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian J.subschemeι
  have : AlgebraicGeometry.IsNoetherian J.subscheme := ⟨⟩
  obtain ⟨u,hu'⟩ := liftReduced f I.subschemeι (by rw [hI,hz])
  refine ⟨_,P,J.subscheme,J.subschemeι,Nat.mul_pos (Nat.mul_pos hc₀ hr₀) hm,hP,
    inferInstance,inferInstance,hJ.trans (Set.union_comm _ _),?_⟩
  apply semiPullOfAffinePowers
  intro O
  have hold : Generates P I.subschemeι (k₀*n) (I.subschemeι ⁻¹ᵁ (π ⁻¹ᵁ O.1)) := by
    have h := (generatesAcrossPresentations hx hR hP (hgen O)).pullOpen u
    rw [← Scheme.Hom.comp_preimage,← Category.assoc,hu',Scheme.Hom.comp_preimage] at h
    exact h
  have he : N.ν ⁻¹ᵁ π ⁻¹ᵁ O.1 = g ⁻¹ᵁ q ⁻¹ᵁ O.1 := by
    rw [← Scheme.Hom.comp_preimage,← Scheme.Hom.comp_preimage,hcomp]
  exact unionLocal hp (varietyChar X) (varietyChar Y) A B him (normalizationConnected N hu)
    hframe hc (π ⁻¹ᵁ O.1) (q ⁻¹ᵁ O.1) he (Line.extendibleOnAffine hq hy hA' hQ O)
    (Nat.mul_pos hk hn) hold

end BCHM.BPF
end
