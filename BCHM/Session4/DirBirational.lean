module

public import BCHM.Session4.InductionBound
public import BCHM.Types.Directed
public import BCHM.Session4.DirFrame
public import BCHM.Session4.DirFibreDimension
import BCHM.Session4.DirMovable
import BCHM.Session4.ExPullback
import BCHM.Session4.ExStepGeometry
import BCHM.Session5.Twists
import BCHM.Session5.DesNef
import BCHM.Session5.MovContractions
import BCHM.Session1.FrameRelations
import BCHM.Session3.Frames
import Mathlib.Tactic.Abel
public import BCHM.Session4.DirRestart
public import BCHM.Session4.Flip
import BCHM.Session4.DirBox
import BCHM.Session4.ExKltComparison
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import BCHM.Session5.MovNef
import BCHM.Steps
import BCHM.Session4.Perturb
import BCHM.Session4.ExDimension
import BCHM.Session4.FibreDimensions
import BCHM.Session5.SteinBase
import BCHM.Session1.EffectiveDegree
import BCHM.GeographySteps
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
import Mathlib.Tactic.Linarith

/-! Normalize the Cartier frames in a wall descent and transfer the
upper nef class to the contracted base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Scaling
open Session1 Session4
variable {k : Type u} [Field k] {X Y W Z U : Variety k}

variable [IsAlgClosed k]

private theorem nef_down {π : X.S ⟶ U.S} {q : Y.S ⟶ U.S}
    (f : Modification X Y) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hπ : ProjectiveOver π) (hq : ProjectiveOver q) (he : f.f ≫ q = π)
    {D : Divisor X} {H : Divisor Y} (hn : Nef π D) (hH : RCartier H)
    (ht : PullsTo f H D) : Nef q H := by
  apply (nefCurveCriterion q hq hy _ hH).mpr
  intro C hv
  have hc : C.cls ∈ ConeOn q (Set.range f.f) := by
    rw [Set.range_eq_univ.mpr (Resolution.surjective f)]
    exact curve_mem hv
  obtain ⟨α,hα,hpush⟩ := pushClosedCone hy hx q hq f.f f.projective C.cls hc
  have hα' : α ∈ Cone π := by rwa [← he]
  have hdeg := cone_nonneg hn.1 ((nefCurveCriterion _ hπ hx _ hn.1).mp hn) hα'
  rw [hpush H D (restrictsOfPull f hy hx hH ht)] at hdeg
  simpa only [Curve.cls,ite_eq_left hH] using hdeg


end BCHM.Scaling
end

/-! Geometric and numerical data for a birational scaling step. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Scaling
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z U : Variety k}
    {s : Stage U} {u : ℝ} {p : ℕ} [InductionBound.{u} p] [CharP k p]

private theorem flip_or_identity (hp : p.Prime) (hr : InScope p s.X)
    (hk : KltPair s.K s.B) (f : Modification s.X Z) (hf : Contraction f.f)
    (hrank : RankOne f.f) (hn : Ample f.f (-s.D)) (htarget : ¬ Small f → QFactorial Z) :
    ∃ (φ : BirationalContraction f.f) (g : Modification φ.Y Z) (D : Divisor φ.Y),
      g.f = φ.ρ ∧ Small g ∧ Contraction g.f ∧ QFactorial φ.Y ∧
      TransformsTo φ s.D D ∧ Ample g.f D ∧
      ((Small f ∧ RankOne g.f) ∨ (¬ Small f ∧ IsIso g.f)) := by
  have hx := hk.1.1
  by_cases hs : Small f
  · obtain ⟨φ,g,D,he,hg,hc,hy,ht,ha⟩ := generalFlip hp hr f hf hs hrank s.fac s.K s.B hk hn
    refine ⟨φ,g,D,he,hg,hc,hy,ht,ha,.inl ⟨hs,?_⟩⟩
    rw [he]
    refine rank_flip f.projective hx s.fac hrank φ hy ?_
    intro E hE
    apply Resolution.coheight_one g hf.2.1
    rw [← Scheme.Hom.comp_apply,he,← φ.overBase,Scheme.Hom.comp_apply]
    exact hs ⟨_,hE⟩
  have hy := htarget hs
  let g := Modification.identity Z
  let φ : BirationalContraction f.f :=
    ⟨Z,hf.2.1,g.f,g.projective,s.X,hx,.identity s.X,f,
      by change 𝟙 _ ≫ f.f = f.f ≫ 𝟙 _; simp,fun E _ => E.property⟩
  obtain ⟨D,hD,_⟩ := transformUnique hx φ s.D
  exact ⟨φ,g,D,rfl,fun E => E.property,NV.contractionOfModification g hf.2.1,hy,hD,
    ample_id hf.2.1 (realCartierOfFactorial hy D),.inr ⟨hs,show IsIso (𝟙 Z.S) by infer_instance⟩⟩

private theorem right_pull (f : Modification X Z) (φ : BirationalContraction f.f)
    (g : Modification φ.Y Z) (hz : IsNormal Z.S) (hx : IsNormal X.S)
    (he : g.f = φ.ρ) (hs : Small g)
    {D : Divisor X} {L : Divisor φ.Y} {H : Divisor Z} (ht : TransformsTo φ D L)
    (hH : RCartier H) (hp : PullsTo f H D) : PullsTo g H L := by
  obtain ⟨J,hJ,_,hpush⟩ := pullbackExists hz φ.normal g H hH
  suffices J = L by rwa [← this]
  ext Q
  obtain ⟨E,hE,_⟩ := φ.b.primeOver φ.normal Q
  let P : Prime X := ⟨_,φ.noExtraction E (by rw [hE,Q.property])⟩
  let R : Prime Z := ⟨_,hs Q⟩
  have hc : f.f P.val = R.val := by
    change f.f (φ.a.f E.val) = g.f Q.val
    rw [← Scheme.Hom.comp_apply,φ.overBase,Scheme.Hom.comp_apply,hE,he]
  exact (hpush R Q rfl).trans (((pullPush f hz hx hH hp R P hc).symm).trans
    (ht E P Q rfl hE).symm)

private theorem target_klt (hk : KltPair s.K s.B) (f : Modification s.X Z)
    (hn : Ample f.f (-s.D)) (φ : BirationalContraction f.f) (hy : QFactorial φ.Y)
    {K B : Divisor φ.Y} (hK : IsCanonical K) (htK : TransformsTo φ s.K K)
    (htB : TransformsTo φ s.B B) : KltPair K B := by
  have hx := hk.1.1
  have hd := realCartierOfFactorial hy (K+B)
  obtain ⟨M,hM,_⟩ := pullbackExists hx φ.normalW φ.a s.D hk.1.2.2
  obtain ⟨N,hN,_⟩ := pullbackExists φ.normal φ.normalW φ.b (K+B) hd
  refine ⟨⟨φ.normal,hK,hd⟩, Directed.transform_nonneg φ htB hk.2.1,
    kltFromComparison φ s.K s.B hk K B hK htK hd M N hM hN (neg_le_neg_iff.mp ?_)⟩
  apply Directed.compare_ample φ f.projective hx hy (G := -(K+B)) _ hn
  · simpa only [neg_one_smul] using pullsSmul φ.a hM (-1)
  · simpa only [neg_one_smul] using pullsSmul φ.b hN (-1)
  intro E P Q hP hQ
  simp only [Stage.D,Finsupp.neg_apply,Finsupp.add_apply,htK E P Q hP hQ,htB E P Q hP hQ]

theorem birational_step_of_target (hp : p.Prime) (hr : InScope p s.X)
    (hk : KltPair s.K s.B) (hn : Nef s.π (s.D+u • s.C))
    (f : Modification s.X Z) (hf : Contraction f.f) (hrank : RankOne f.f)
    (q : Z.S ⟶ U.S) (hq : ProjectiveOver q) (hl : f.f ≫ q = s.π)
    (ha : Ample f.f (-s.D)) (hdesc : ∃ H, Restricts f.f H (s.D+u • s.C))
    (hy : ¬ Small f → QFactorial Z) :
    ∃ t : Stage U, Nonempty (Wall s t u) ∧ KltPair t.K t.B ∧ Nef t.π (t.D+u • t.C) := by
  have hx := hk.1.1
  obtain ⟨φ,g,D,hg,hs,hc,hy,ht,ha',hstep⟩ := flip_or_identity hp hr hk f hf hrank ha hy
  have hcomm : φ.a.f ≫ f.f = φ.b.f ≫ g.f := by rw [hg,φ.overBase]
  obtain ⟨L,⟨hL,haL⟩,_⟩ := canonicalLift φ.a hx φ.normalW _ hk.1.2.1
  obtain ⟨K,hK,hbL⟩ := canonical_down φ.b φ.normalW φ.normal hL
  obtain ⟨B,hB,_⟩ := transformUnique hx φ s.B
  obtain ⟨C,hC,_⟩ := transformUnique hx φ s.C
  have htK : TransformsTo φ s.K K := fun E P Q hP hQ =>
    (hbL Q E hQ).symm.trans (haL P E hP)
  have htD : TransformsTo φ s.D (K+B) := fun E P Q hP hQ =>
    congrArg₂ (· + ·) (htK E P Q hP hQ) (hB E P Q hP hQ)
  have hk' := target_klt hk f ha φ hy hK htK hB
  let t : Stage U := ⟨φ.Y,g.f ≫ q,⟨IsProjectiveMorphism.comp g.projective.1 hq.1,by rw [Category.assoc,hq.2,g.projective.2]⟩,hy,K,B,C,Directed.dlt_of_klt hk'⟩
  have hpos : Ample g.f t.D := by
    change Ample g.f (K+B)
    rwa [← (transformUnique hx φ s.D).unique ht htD]
  obtain ⟨_,hdesc⟩ := hdesc
  obtain ⟨H,hH,hpull⟩ := normalize_descent f hdesc
  have hpull' : PullsTo g H (t.D+u • t.C) := by
    apply right_pull f φ g hf.2.1 hx hg hs _ hH hpull
    intro E P Q hP hQ
    change (K+B) Q + u • C Q = s.D P + u • s.C P
    rw [htD E P Q hP hQ,hC E P Q hP hQ]
  have hres := restrictsOfPull g hf.2.1 φ.normal hH hpull'
  have hnef := nef_down f hx hf.2.1 s.proj hq hl hn hH hpull
  exact ⟨t,⟨⟨Z,q,hq,f,g,hl,rfl,hf,hc,hrank,hs,hstep,ha,hpos,φ.W,φ.normalW,φ.a,φ.b,
      hcomm,⟨L,hL,haL,hbL⟩,hB,hC,hn,⟨H,restrictsOfPull f hf.2.1 hx hH hpull,hres⟩⟩⟩,
    hk',NV.nefOfRestriction hf.2.1 φ.normal t.proj hq g.f rfl hnef hres⟩

end BCHM.Scaling
end
