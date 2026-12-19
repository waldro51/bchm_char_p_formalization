module

public import BCHM.Session4.FaceTransfer
import BCHM.Session4.ExDltComparison
import BCHM.Session4.ExStepGeometry
import BCHM.Session4.ExPullback
import BCHM.Session4.DirRestart
import BCHM.Session4.DirWall
import BCHM.Session5.MovNef
import BCHM.Session5.MovContractions
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4 Scaling

variable {k : Type u} [Field k] [IsAlgClosed k] {U X Y Z : Variety k} {s : Stage U} {u : ℝ}

/-- Data of the birational step before checking the restriction of the weight
to the new floor. -/
structure Bare (S : FaceModel U) (u : ℝ) where
  t : Stage U
  M : Divisor t.X
  C : Divisor t.X
  Z : Variety k
  q : Z.S ⟶ U.S
  proj : ProjectiveOver q
  f : Modification S.s.X Z
  g : Modification t.X Z
  «over» : f.f ≫ q = S.s.π ∧ g.f ≫ q = t.π
  contraction : Contraction f.f ∧ Contraction g.f ∧ RankOne f.f ∧ Small g
  type : (Small f ∧ RankOne g.f) ∨ (¬ Small f ∧ IsIso g.f)
  signs : Ample f.f (-S.s.D) ∧ Ample g.f t.D
  W : Variety k
  normal : IsNormal W.S
  a : Modification W S.s.X
  b : Modification W t.X
  comm : a.f ≫ f.f = b.f ≫ g.f
  frame : ∃ K, IsCanonical K ∧ PushesTo a K S.s.K ∧ PushesTo b K t.K
  transform : SameTransform a b S.s.B t.B ∧ SameTransform a b S.s.C t.C ∧
    SameTransform a b S.C C
  weight : ∃ P, QCartier P ∧ QPull f.f S.M P ∧ QPull g.f M P
  wall : ∃ P, Restricts f.f P (S.s.D + u • S.s.C) ∧ Restricts g.f P (t.D + u • t.C)
  weightTransform : SameTransform a b S.M M
  weightNef : Nef t.π M
  upper : NefOnZero t.π M (t.D+u • t.C)

/-- Descent of the two divisors and the usual flip comparison suffice.
The face condition is passed across the graph by lifting classes. -/
theorem bareStep (S : FaceModel U) (hu : NefOnZero S.s.π S.M (S.s.D+u • S.s.C))
    (f : Modification S.s.X Z) (hf : Contraction f.f) (hrank : RankOne f.f)
    (q : Z.S ⟶ U.S) (hq : ProjectiveOver q) (hl : f.f ≫ q = S.s.π)
    (ha : Ample f.f (-S.s.D)) (hflip : Small f → FlipExists f S.s.K S.s.B)
    (hfac : ¬ Small f → QFactorial Z) (hd : BCHM.Descent f.f (S.s.D+u • S.s.C))
    (hm : BCHM.Descent f.f S.M) : Nonempty (Bare S u) := by
  let s := S.s
  obtain ⟨_,hr⟩ := hd.1
  obtain ⟨H,hH,hpull⟩ := normalize_descent f hr
  obtain ⟨P,hP,hMP⟩ := normalizeWeight f S.valid.2.2.2.2.1 hm
  have hx := s.pair.1.2.1.1
  obtain ⟨φ,g,D,hg,hs,hc,hy,ht,ha',hstep⟩ := floorFlipOrIdentity f hf hrank hflip hfac
  have hcomm : φ.a.f ≫ f.f = φ.b.f ≫ g.f := by rw [hg,φ.overBase]
  obtain ⟨L,⟨hL,haL⟩,_⟩ := canonicalLift φ.a hx φ.normalW _ s.pair.1.2.1.2.1
  obtain ⟨K,hK,hbL⟩ := canonical_down φ.b φ.normalW φ.normal hL
  obtain ⟨B,hB,_⟩ := transformUnique hx φ s.B
  obtain ⟨C,hC,_⟩ := transformUnique hx φ s.C
  have htK : TransformsTo φ s.K K := fun E P Q hP hQ =>
    (hbL Q E hQ).symm.trans (haL P E hP)
  have htD : TransformsTo φ s.D (K+B) := fun E P Q hP hQ =>
    congrArg₂ (· + ·) (htK E P Q hP hQ) (hB E P Q hP hQ)
  have hpos : Ample g.f (K+B) := by
    rwa [← (transformUnique hx φ s.D).unique ht htD]
  have hKB := realCartierOfFactorial hy (K+B)
  obtain ⟨M,hM,_,_⟩ := pullbackExists hx φ.normalW φ.a s.D s.pair.1.2.1.2.2
  obtain ⟨N,hN,_,_⟩ := pullbackExists φ.normal φ.normalW φ.b (K+B) hKB
  have hNeg : TransformsTo φ (-s.D) (-(K+B)) := fun E P Q hP hQ => by
    simp only [Finsupp.neg_apply, htD E P Q hP hQ]
  have hle : N ≤ M := neg_le_neg_iff.mp (Directed.compare_ample φ f.projective hx hy hNeg ha
    (by simpa only [neg_one_smul] using pullsSmul φ.a hM (-1))
    (by simpa only [neg_one_smul] using pullsSmul φ.b hN (-1)))
  have hdlt : Dlt K B := dltFromAmpleComparison f φ g hg hf hc s.pair hK hKB htK hB ha hpos hM hN hle
  let t : Stage U := ⟨φ.Y,g.f ≫ q,
    ⟨IsProjectiveMorphism.comp g.projective.1 hq.1,by rw [Category.assoc,hq.2,g.projective.2]⟩,
    hy,K,B,C,hdlt⟩
  have hpull' : PullsTo g H (t.D+u • t.C) := by
    apply pullsToWallTransform f hf.2.1 hx φ g hg hs hH hpull
    intro E P Q hP hQ
    change (K+B) Q + u • C Q = s.D P + u • s.C P
    rw [htD E P Q hP hQ,hC E P Q hP hQ]
  have hres := restrictsOfPull g hf.2.1 φ.normal hH hpull'
  obtain ⟨R,hR,_⟩ := transformUnique hx φ S.M
  obtain ⟨G,hG,_⟩ := transformUnique hx φ S.C
  have hP' := realOfQ hP
  have hRP := pullsToWallTransform f hf.2.1 hx φ g hg hs hP' hMP hR
  have hm' : Nef s.π S.M := S.valid.2.2.2.2.2.1
  have hn := nef_down f hx hf.2.1 s.proj hq hl hm' hP' hMP
  have hw := restrictsOfPull f hf.2.1 hx hH hpull
  have hfM := restrictsOfPull f hf.2.1 hx hP' hMP
  have hgM := restrictsOfPull g hf.2.1 φ.normal hP' hRP
  refine ⟨t,R,G,Z,q,hq,f,g,⟨hl,rfl⟩,⟨hf,hc,hrank,hs⟩,hstep,⟨ha,hpos⟩,
    φ.W,φ.normalW,φ.a,φ.b,hcomm,⟨L,hL,haL,hbL⟩,⟨hB,hC,hG⟩,
    ⟨P,hP,pullWeight f hx hf.2.1 hP hMP,pullWeight g φ.normal hf.2.1 hP hRP⟩,
    ⟨H,hw,hres⟩,hR,?_,?_⟩
  · exact NV.nefOfRestriction hf.2.1 φ.normal t.proj hq g.f rfl hn hgM
  · exact transfer f g hx φ.normal hf.2.1 hq hl rfl hw hres hfM hgM hu

end BCHM.BPF.Face
end
end
