module

public import BCHM.Session4.InductionBound
public import BCHM.BasePointFreeStages
public import BCHM.Session4.StageGenericLift
import BCHM.Session4.StagePoint
import BCHM.Session4.OpenMargin
import BCHM.Session3.OpenModel
import BCHM.Session5.Ample
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session3.Open Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}
variable {K B L : Divisor X} {p : ℕ} [InductionBound.{u} p] [CharP k p]

set_option maxHeartbeats 1400000 in
theorem genericWeightWithPositiveDescentBounded
    (positiveDescent : ∀ {T V : Variety k} {f : T.S ⟶ V.S} {A D M : Divisor T},
      InScope p T → topologicalKrullDim T.S ≤ topologicalKrullDim X.S →
      ProjectiveOver f → Margin f A D M →
      0 < topologicalKrullDim (Set.range (⇑f)) → Descent f M)
    (hd : InScope p X) (h : ReducedSetting π K B L) (hpt : PointBase U)
    (R : FlatReduction π L) (M : Divisor R.W) (hm : PullsTo R.a L M) :
    GenericTrivial R.b M := by
  obtain ⟨hU,hπ,_,hkl,_,hL,hLN,hA⟩ := h
  let : IsAffine U.S := hU
  let V := openPart R.Y R.O R.dense
  let O := R.b ⁻¹ᵁ R.O
  have hO : (O : Set R.W.S).Nonempty := by
    obtain ⟨v,hv⟩ := R.dense
    obtain ⟨w,rfl⟩ := R.contraction.2.2.1 v
    exact ⟨w,hv⟩
  let T := openPart R.W O hO
  let j : T.S ⟶ R.W.S := O.ι
  let i : T.S ⟶ X.S := j ≫ R.a.f
  let v : V.S ⟶ R.Y.S := R.O.ι
  let f : T.S ⟶ V.S := R.b ∣_ R.O
  have hf : Contraction f := contractionOpen R.contraction R.O R.dense hO
  let : IsAffine V.S := R.affine
  let : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion O.ι)
  let : IsOpenImmersion v := inferInstanceAs (IsOpenImmersion R.O.ι)
  let : IsOpenImmersion i := by
    change IsOpenImmersion ((R.b ⁻¹ᵁ R.O).ι ≫ R.a.f)
    rw [← R.openGraph.2,← morphismRestrict_ι]
    have := R.openGraph.1
    infer_instance
  have hi : i ≫ X.toSpec = T.toSpec := by
    change (j ≫ R.a.f) ≫ X.toSpec = j ≫ R.W.toSpec
    rw [Category.assoc,R.a.projective.2]
  have he : j ≫ R.b = f ≫ v := (morphismRestrict_ι R.b R.O).symm
  have hpre : Set.range j = R.b ⁻¹' Set.range v := by
    rw [show Set.range j = (O : Set R.W.S) from O.range_ι,
      show Set.range v = (R.O : Set R.Y.S) from R.O.range_ι]
    rfl
  have hx := hkl.1.1
  have ht : IsNormal T.S := normalOpenPart R.W R.normal _
  have hdim : InScope p T := ⟨hd.1,
    i.isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le.trans_lt hd.2⟩
  have hpos : 0 < topologicalKrullDim (Set.range (⇑f)) := by
    have := finiteTypeStructure R.Y
    have hdimV : topologicalKrullDim V.S = topologicalKrullDim R.Y.S :=
      (topologicalKrullDim_eq_of_isOpen k R.Y.S R.Y.toSpec R.O R.O.isOpen R.dense).symm
    rw [Set.range_eq_univ.mpr hf.2.2.1,(Homeomorph.Set.univ V.S).isHomeomorph.topologicalKrullDim_eq,hdimV]
    exact R.positive
  have hqc : QCartier (divisor i L) := by
    obtain ⟨n,hn,hnL⟩ := hL
    exact ⟨n,hn,by
      have heq : n • divisor i L = divisor i (n • L) := by ext Q; rfl
      rw [heq]
      exact cartier i hnL⟩
  have hreal := onOpenReal i hLN.1
  have hdegree (C : Curve T) (hC : C.Vertical f) : degree C (divisor i L) = 0 := by
    let E := curveOnOpen i hi C
    have hdeg := degreeOnOpen hx ht i hi C hLN.1
    obtain ⟨c⟩ := (show Nonempty C.T.S from inferInstance)
    have htest : Set.range (⇑E.f) ⊆ R.a.f '' (R.b ⁻¹' {v (f (C.f c))}) := by
      rintro _ ⟨x,rfl⟩
      refine ⟨j (C.f x),?_,?_⟩
      · change (j ≫ R.b) (C.f x) = v (f (C.f c))
        rw [he]
        exact congrArg v (hC x c)
      · rfl
    have hv : v (f (C.f c)) ∈ R.O := (f (C.f c)).property
    exact hdeg.trans (R.null _ hv E htest)
  have hnef : Nef f (divisor i L) :=
    (nefCurveCriterion f hf.1 ht _ hreal).mpr (fun C hC => (hdegree C hC).ge)
  have hzero : NumEq f (divisor i L) 0 := by
    rw [NumEq,sub_zero]
    exact ⟨hreal,hdegree⟩
  have hA' := ampleOnOpenAffine (g := f) hx (pointStructureIso hpt) i hA
  rw [show divisor i (L - (K+B)) = (1 : ℝ) • divisor i L - (divisor i K + divisor i B)
    by rw [one_smul]; ext Q; rfl] at hA'
  have hmargin : Margin f (divisor i K) (divisor i B) (divisor i L) :=
    ⟨onOpenKlt i hi ht hkl,hqc,hnef,1,one_pos,Session5.nefOfAmple hA',
      ⟨_,hA',le_rfl⟩⟩
  obtain ⟨P,hP,hpull⟩ := positiveDescent hdim
    i.isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le hf.1 hmargin hpos hf hzero
  have htr := genericTrivialOfQPull hf hpull
  have hML := pulledDivisorOnOpen R.a hx R.normal j i rfl hm
  apply genericTrivialOnOpen R.b f j v he hpre
  rw [hML]
  exact htr

theorem genericWeightWithPositiveDescent
    (positiveDescent : ∀ {T V : Variety k} {f : T.S ⟶ V.S} {A D M : Divisor T},
      InScope p T → ProjectiveOver f → Margin f A D M →
      0 < topologicalKrullDim (Set.range (⇑f)) → Descent f M)
    (hd : InScope p X) (h : ReducedSetting π K B L) (hpt : PointBase U)
    (R : FlatReduction π L) (M : Divisor R.W) (hm : PullsTo R.a L M) :
    GenericTrivial R.b M := by
  exact genericWeightWithPositiveDescentBounded (fun hdim _ => positiveDescent hdim) hd h hpt R M hm

end BCHM.BPF
end
