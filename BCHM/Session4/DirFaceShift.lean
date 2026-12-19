module

public import BCHM.Session4.DirFaceFloor
public import BCHM.Session4.DirRestricts
public import BCHM.Session4.DirShiftBase
public import BCHM.Session4.DirTail
import BCHM.Session4.ExGraph
import BCHM.Session4.ExDltComparison
import BCHM.Session4.ExPullback
import BCHM.Session1.BBRestriction
import BCHM.Session1.Linear
import BCHM.Session1.FrameRelations
import BCHM.Session5.Relative
import BCHM.Session5.Twists
import BCHM.Session5.Principal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Transfer a perturbation in the class of the weight. Normalize its
rational frame before comparing actual strict transforms. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4 _root_.BCHM.Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {U X Y : Variety k}
  {S T : FaceModel U} {u c : ℝ}

abbrev marking (w : FaceStep S T u) : BirationalContraction S.s.π where
  Y := T.s.X
  normal := normal T
  ρ := T.s.π
  projective := T.s.proj
  W := w.W
  normalW := w.normal
  a := w.a
  b := w.b
  overBase := by rw [← w.«over».1,← w.«over».2,← Category.assoc,w.comm,Category.assoc]
  noExtraction := (wallMark (localWall w)).noExtraction

set_option maxHeartbeats 900000 in
theorem weight_transform (w : FaceStep S T u) :
    ∃ H M, RCartier H ∧ PullsTo w.f H S.M ∧
      SameTransform w.a w.b S.M M ∧ RelLinEq T.s.π M T.M := by
  obtain ⟨P,_,hf,hg⟩ := w.weight
  obtain ⟨n,hn,hf⟩ := hf.exact
  obtain ⟨m,hm,hg⟩ := hg.exact
  let r := m*n
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hm hn).ne'
  have hf' : RestrictsCartier w.f.f (r • P) (r • S.M) := by
    unfold r; rw [mul_smul,mul_smul]; exact restrict_nat hf m
  have hg' : RestrictsCartier w.g.f (r • P) (r • T.M) := by
    unfold r; rw [Nat.mul_comm,mul_smul,mul_smul]; exact restrict_nat hg n
  have hz := w.contraction.1.2.1
  obtain ⟨A,hA⟩ := restrictCartier_exists hz (𝟙 w.Z.S) hf'.1
  obtain ⟨H,hH,hfH⟩ := normalized_restriction w.f hA (restrictCartierThrough hz hA
    (show RestrictsCartier (w.f.f ≫ 𝟙 w.Z.S) (r • P) (r • S.M) by rwa [Category.comp_id]))
  obtain ⟨G,hG,_⟩ := transformUnique (normal S) (marking w) (r • S.M)
  have hgH : PullsTo w.g H G :=
    pullsToWallTransform w.f hz (normal S) (wallMark (localWall w)) w.g rfl w.contraction.2.2.2
      (realCartier hH.2.1) hfH hG
  have hZ : RestrictsCartier w.g.f 0 (G-r • T.M) := by
    have hg'' : RestrictsCartier w.g.f H (r • T.M) := restrictCartierThrough hz hH
      (show RestrictsCartier (w.g.f ≫ 𝟙 w.Z.S) (r • P) (r • T.M) by rwa [Category.comp_id])
    simpa only [← sub_eq_add_neg,sub_self] using restrict_add
      (restrictsCartierOfPull w.g hz (normal T) hH.2.1 hgH) (restrict_neg hg'')
  obtain ⟨s,hs⟩ := restrict_principal hz hZ
  have hL : RelLinEq T.s.π G (r • T.M) :=
    (RelLinEq.ofTwist (Session5.principalTwist hs T.s.π)).congrDiff (by abel)
  let d := (r : ℝ)⁻¹
  have cancel {Y : Variety k} (D : Divisor Y) : d • (r • D) = D := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; exact inv_smul_smul₀ hr D
  refine ⟨d • H,d • G,realSmul (realCartier hH.2.1) _,?_,?_,?_⟩
  · simpa only [cancel] using pullsSmul w.f hfH d
  · simpa only [cancel] using smul_transform d
      (show SameTransform w.a w.b (r • S.M) G from hG)
  · simpa only [cancel] using hL.smul d

set_option maxHeartbeats 1100000 in
theorem shift_data (w : FaceStep S T u) {F : Divisor S.s.X} {G : Divisor T.s.X}
    (he : RelLinEq S.s.π F (S.s.B+c • S.M)) (hG : SameTransform w.a w.b F G) :
    RelLinEq T.s.π G (T.s.B+c • T.M) ∧
    ∃ J, RCartier J ∧ PullsTo w.f J (F-S.s.B) ∧ PullsTo w.g J (G-T.s.B) := by
  obtain ⟨H,M,hH,hf,hM,hM'⟩ := weight_transform w
  have htr : TransformsTo (marking w) (S.s.B+c • S.M) (T.s.B+c • M) :=
    sum_transform w.transform.1 (smul_transform c hM)
  have hrel := (Session5.transportRelation (normal S) (marking w) he hG htr).1
  refine ⟨RelLinEq.trans hrel ((RelLinEq.refl T.s.π T.s.B).add (hM'.smul c)),?_⟩
  rw [← w.«over».1] at he
  obtain ⟨n,d,A,ha,hA⟩ := he
  choose L hL hpull using fun i => Session5.downTwist w.f w.contraction.1.2.1
    (normal S) (π := w.q) (ha i)
  let J := ∑ i, d i • L i
  have hJ : RCartier J := ⟨n,d,L,fun i => (hL i).1,rfl⟩
  have hleft : PullsTo w.f J (F-(S.s.B+c • S.M)) := by rw [hA]; exact Session5.sumPull _ _ hpull
  have hR := realAdd hJ (realSmul hH c)
  have hl : PullsTo w.f (J+c • H) (F-S.s.B) := by
    have hp := pullbackLinear w.f _ _ _ _ hleft hf c
    rwa [show F-(S.s.B+c • S.M)+c • S.M = F-S.s.B by abel] at hp
  refine ⟨_,hR,hl,pullsToWallTransform w.f w.contraction.1.2.1 (normal S)
    (wallMark (localWall w)) w.g rfl w.contraction.2.2.2 hR hl ?_⟩
  exact sub_transform hG w.transform.1

theorem ample_shift {f : X.S ⟶ Y.S} (hf : ProjectiveOver f) (hx : IsNormal X.S)
    {D G : Divisor X} (ha : Ample f D) (hg : RCartier G) (he : NumEq f G D) :
    Ample f G := by
  have hd := ampleReal ha
  apply (ampleConeCriterion f hf hx G hg).mpr
  intro α hα hn
  rw [cone_eq hg hd (fun C hv => degree_eq hx hg hd he hv) hα]
  exact (ampleConeCriterion f hf hx D hd).mp ha α hα hn

structure Shifted (S : FaceModel U) (c : ℝ) where
  F : Divisor S.s.X
  pair : Dlt S.s.K F
  rel : RelLinEq S.s.π F (S.s.B+c • S.M)
  keep : ∀ P, S.s.B P = 1 → F P = 1

abbrev Shifted.stage (A : Shifted S c) : Stage U := altered S.s A.F A.pair

theorem signs_shift (w : FaceStep S T u) {F : Divisor S.s.X} {G : Divisor T.s.X}
    {J : Divisor w.Z} (hJ : RCartier J)
    (hf : PullsTo w.f J (F-S.s.B)) (hg : PullsTo w.g J (G-T.s.B)) :
    Ample w.f.f (-(S.s.K+F)) ∧ Ample w.g.f (T.s.K+G) ∧ NumEq w.f.f S.s.D (S.s.K+F) := by
  have h1 : NumEq w.f.f S.s.D (S.s.K+F) := by
    refine ⟨realCartierOfFactorial S.s.fac _,fun C hv => ?_⟩
    have hz := degreePullConstant w.f w.contraction.1.2.1 (normal S) C hv hJ hf
    rw [show S.s.D-(S.s.K+F) = -(F-S.s.B) by unfold Stage.D; abel,
      degreeNeg (normal S) C (realCartierOfFactorial S.s.fac _),hz,neg_zero]
  refine ⟨ample_shift w.f.projective (normal S) w.signs.1
    (realCartierOfFactorial S.s.fac _) ?_,ample_shift w.g.projective (normal T) w.signs.2
    (realCartierOfFactorial T.s.fac _) ?_,h1⟩
  · rwa [NumEq,neg_sub_neg]
  · refine ⟨realCartierOfFactorial T.s.fac _,fun C hv => ?_⟩
    rw [show T.s.K+G-T.s.D = G-T.s.B by unfold Stage.D; abel]
    exact degreePullConstant w.g w.contraction.2.1.2.1 (normal T) C hv hJ hg

set_option maxHeartbeats 1400000 in
theorem advance (w : FaceStep S T u) (hu : 0 < u) (A : Shifted S c) :
    ∃ B : Shifted T c, SameTransform w.a w.b A.F B.F := by
  obtain ⟨G,hG,_⟩ := transformUnique (normal S) (marking w) A.F
  obtain ⟨hrel,J,hJ,hf,hg⟩ := shift_data w A.rel hG
  obtain ⟨ha,hb,hnum⟩ := signs_shift w hJ hf hg
  let l := localWall w
  let φ := wallMark l
  obtain ⟨_,_,M,N,_,_,hM,hN,hle,_⟩ := wall_difference l 0 hu
  have hgraph : GraphDifference φ S.s.D (M-N) := ⟨T.s.D,M,N,wall_adj l,hM,hN,rfl⟩
  have hR := realCartierOfFactorial S.s.fac (S.s.K+A.F)
  obtain ⟨G',P,Q,htr,hP,hQ,he⟩ := Session4.graphNumerical (normal S) φ T.s.fac
    _ _ hR hnum _ hgraph
  have ht : TransformsTo φ (S.s.K+A.F) (T.s.K+G) :=
    sum_transform (wall_canonical l) (show SameTransform w.a w.b A.F G from hG)
  obtain rfl := (transformUnique (normal S) φ _).unique htr ht
  have hle' : Q ≤ P := sub_nonneg.mp (he ▸ sub_nonneg.mpr hle)
  have hd := dltFromAmpleComparison w.f φ w.g rfl w.contraction.1 w.contraction.2.1
    A.pair T.s.pair.1.2.1.2.1 (realCartierOfFactorial T.s.fac _) (wall_canonical l)
    hG ha hb hP hQ hle'
  refine ⟨⟨G,hd,hrel,fun R hR => ?_⟩,hG⟩
  obtain ⟨E,hE⟩ := (w.b.primeOver (normal T) R).exists
  let I : Prime S.s.X := ⟨w.a.f E.val,(marking w).noExtraction E (by
    change Order.coheight (w.b.f E.val) = 1; rw [hE,R.property])⟩
  exact (hG E I R rfl hE).trans (A.keep I ((w.transform.1 E I R rfl hE).symm.trans hR))

set_option maxHeartbeats 1000000 in
def shiftedWall (w : FaceStep S T u) (A : Shifted S c) (B : Shifted T c)
    (h : SameTransform w.a w.b A.F B.F)
    (hn : Nef S.s.π (S.s.D+u • S.s.C+c • S.M)) :
    Wall A.stage B.stage u where
  Z := w.Z
  q := w.q
  proj := w.proj
  f := w.f
  g := w.g
  left := w.«over».1
  right := w.«over».2
  cf := w.contraction.1
  cg := w.contraction.2.1
  rank := w.contraction.2.2.1
  small := w.contraction.2.2.2
  step := w.type
  neg := by
    obtain ⟨_,_,hj,hf,hg⟩ := shift_data w A.rel h
    exact (signs_shift w hj hf hg).1
  pos := by
    obtain ⟨_,_,hj,hf,hg⟩ := shift_data w A.rel h
    exact (signs_shift w hj hf hg).2.1
  W := w.W
  normal := w.normal
  a := w.a
  b := w.b
  comm := w.comm
  canonical := w.frame
  boundary := h
  scaling := w.transform.2.1
  nef := by
    have hd := realCartierOfFactorial S.s.fac (S.s.K+A.F+u • S.s.C)
    have he : RelLinEq S.s.π (S.s.K+A.F+u • S.s.C) (S.s.D+u • S.s.C+c • S.M) :=
      A.rel.congrDiff (by unfold Stage.D; abel)
    apply (nefCurveCriterion _ S.s.proj (normal S) _ hd).mpr
    intro C hv
    rw [degree_eq (normal S) hd hn.1 (numericalOfLinear _ S.s.proj (normal S) _ _ he) hv]
    exact (nefCurveCriterion _ S.s.proj (normal S) _ hn.1).mp hn C hv
  descent := by
    obtain ⟨_,J,hj,hf,hg⟩ := shift_data w A.rel h
    obtain ⟨H,hf',hg'⟩ := w.wall
    refine ⟨H+J,?_,?_⟩
    · have ht := restrictLinear hf' (restrictsOfPull w.f w.contraction.1.2.1 (normal S) hj hf) 1
      rw [one_smul,one_smul,show S.s.D+u • S.s.C+(A.F-S.s.B) =
        S.s.K+A.F+u • S.s.C by unfold Stage.D; abel] at ht
      exact ht
    · have ht := restrictLinear hg' (restrictsOfPull w.g w.contraction.2.1.2.1 (normal T) hj hg) 1
      rw [one_smul,one_smul,show T.s.D+u • T.s.C+(B.F-T.s.B) =
        T.s.K+B.F+u • T.s.C by unfold Stage.D; abel] at ht
      exact ht

end BCHM.BPF.Face
end
