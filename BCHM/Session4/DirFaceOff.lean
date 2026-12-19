module

public import BCHM.Session4.DirFaceStep
public import BCHM.Session4.DirSafe
import BCHM.Session4.DirCuts
import BCHM.Session4.DirTail
import BCHM.Session4.DirSupport
import BCHM.Session4.DirSNC
import BCHM.Session4.ExGraph
import BCHM.Session4.ExPullback
import BCHM.Session4.NonLocus
import BCHM.Session4.ExSNC
import BCHM.Session4.Perturb
import BCHM.Session2.ResolutionStalk
import BCHM.Session3.GStepsSupport
import BCHM.Session5.MovLifts
import BCHM.Session5.Twists
import BCHM.Session1.Linear
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
import Mathlib.Tactic.Linarith

/-! A curve off the floor lifts to the previous model with the same
parametrization. No Cartier index on the new model is needed. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4 _root_.BCHM.Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {U X Y : Variety k}
  {S T : FaceModel U} {u : ℝ} {p : ℕ} [CharP k p]

theorem generic_image (a : Modification X Y) :
    a.f (genericPoint X.S) = genericPoint Y.S := by
  obtain ⟨x,hx⟩ := Resolution.surjective a (genericPoint Y.S)
  exact ((show a.f (genericPoint X.S) ⤳ genericPoint Y.S from
    hx ▸ (genericPoint_specializes x).map a.f.continuous).antisymm (genericPoint_specializes _)).eq

theorem off_generic (a : Modification X Y) : IsoAt a.f (genericPoint Y.S) := by
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  obtain ⟨O,⟨y,hy⟩,hi⟩ := NV.isoOpenOfBirational a.f a.birational
  exact ⟨O,(genericPoint_specializes y).mem_open O.isOpen hy,hi⟩

theorem point_place (hp : p.Prime) {K B : Divisor X} (h : SubPair K B)
    (x : X.S) (hx : x ≠ genericPoint X.S) : ∃ u : Place X, u.center = x := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {x})
  have hI : (I.support : Set X.S) = closure {x} :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hne : I.support ≠ ⊤ := by
    intro he
    have hz : genericPoint X.S ∈ (I.support : Set X.S) := by rw [he]; trivial
    exact hx (((specializes_iff_mem_closure.mpr (hI.subset hz)).antisymm
      (genericPoint_specializes x)).eq)
  obtain ⟨W,a,_,_,_,hw,_,_,_,_,hinv,_⟩ := resolveMarked hp h 0 realZero {I} (by simpa using hne)
  obtain ⟨E,hE⟩ := prime_of_invertible a hw x I hI (hinv I (Finset.mem_singleton_self _))
  exact ⟨⟨W,hw,a,E⟩,hE⟩

set_option maxHeartbeats 1200000 in
theorem iso_remainder {s t : Stage U} {v : ℝ} (hp : p.Prime)
    (w : Wall s t v) (hv : 0 < v) {A : Divisor s.X} {G : Divisor t.X}
    (ha : QCartier A) (heff : 0 ≤ A) (htrans : SameTransform w.a w.b A G)
    (hz : NumEq w.f.f 0 (s.D+A)) (y : t.X.S) (hn : y ∉ support G) :
    IsoAt w.g.f (w.g.f y) ∧ ∃ x : s.X.S, x ∉ support A ∧
      w.f.f x = w.g.f y ∧ IsoAt w.f.f (w.f.f x) := by
  by_cases h : y = genericPoint t.X.S
  · rw [h,generic_image]
    exact ⟨off_generic w.g,_,genericOutside A,generic_image w.f,
      by rw [generic_image]; exact off_generic w.f⟩
  obtain ⟨u,hu⟩ := point_place hp t.pair.1.2.1 y h
  have hx := s.pair.1.2.1.1
  have hy := t.pair.1.2.1.1
  obtain ⟨T,a,b,ht,he⟩ := commonModel hy w.b u.a
  obtain ⟨F,hF⟩ := (b.primeOver u.normal u.E).exists
  let l := composeModification a w.a
  let r := composeModification b u.a
  have comm : l.f ≫ w.f.f = r.f ≫ w.g.f := by
    change (a.f ≫ w.a.f) ≫ _ = (b.f ≫ u.a.f) ≫ _
    rw [Category.assoc,w.comm,← Category.assoc,he]
  have tr {D : Divisor s.X} {G : Divisor t.X} (hd : SameTransform w.a w.b D G) :
      SameTransform l r D G := by
    intro J P Q hP hQ
    let R : Prime w.W := ⟨_,Resolution.coheight_one w.a hx _ (by
      change Order.coheight (l.f J.val) = 1; rw [hP,P.property])⟩
    refine hd R P Q hP ?_
    change w.b.f (a.f J.val) = _
    rw [← Scheme.Hom.comp_apply,he]
    exact hQ
  obtain ⟨K,hK,hKx,hKy⟩ := w.canonical
  obtain ⟨L,⟨hL,hpL⟩,_⟩ := canonicalLift a w.normal ht K hK
  have hl : PushesTo l L s.K := PushesTo.compose rfl hx w.normal hKx hpL
  have hr' : PushesTo r L t.K := PushesTo.compose he hy w.normal hKy hpL
  let W : Wall s t v := { w with
    W := T
    normal := ht
    a := l
    b := r
    comm := comm
    canonical := ⟨L,hL,hl,hr'⟩
    boundary := tr w.boundary
    scaling := tr w.scaling }
  let φ : BirationalContraction w.f.f :=
    ⟨t.X,hy,w.g.f,w.g.projective,T,ht,l,r,comm,(wallMark W).noExtraction⟩
  have hz' : GraphDifference φ 0 0 := ⟨0,0,0,fun _ _ _ _ _ => rfl,
    NV.pullsZero _,NV.pullsZero _,(sub_self _).symm⟩
  obtain ⟨J,P,Q,hJ,hP,hQ,hPQ⟩ := Session4.graphNumerical hx φ t.fac 0 (s.D+A) (realCartierOfFactorial s.fac _) hz 0 hz'
  have htr : TransformsTo φ (s.D+A) (t.D+G) :=
    sum_transform (wall_adj W) (tr htrans)
  obtain rfl := (transformUnique hx φ _).unique hJ htr
  have hqp : Q = P := (sub_eq_zero.mp hPQ.symm).symm
  subst Q
  obtain ⟨_,_,D,N,_,_,hD,hN,hle,_⟩ := wall_difference W 0 hv
  have hfy : r.f F.val = y := by
    change u.a.f (b.f F.val) = _
    rw [hF]
    exact hu
  have hdel : PullsTo l A (P-D) := by
    simpa only [add_sub_cancel_left] using pullsSub l hP hD
  have hdel' : PullsTo r G (P-N) := by
    simpa only [add_sub_cancel_left] using pullsSub r hQ hN
  have heq : P F = N F := by
    let O : t.X.S.Opens := ⟨(support G)ᶜ,(supportClosed G).isOpen_compl⟩
    apply sub_eq_zero.mp
    apply coeff_local_zero hy O (show r.f F.val ∈ O from by rw [hfy]; exact hn) (hdel' F)
    intro I hI
    exact by_contra fun h => hI (Set.mem_iUnion₂.mpr ⟨I,Finsupp.mem_support_iff.mpr h,subset_closure rfl⟩)
  have hlow : D F ≤ P F := sub_nonneg.mp ((hdel F).nonneg hx heff)
  have heq' : N F = D F := le_antisymm (hle F) (hlow.trans_eq heq)
  have hgood : l.f F.val ∉ support A := by
    intro hbad
    have hm : F.val ∈ support (P-D) := by rw [Graphs.pull_support_eq hx ht ha heff hdel]; exact hbad
    exact Finsupp.mem_support_iff.mp (support_prime_iff.mpr hm) (by
      rw [Finsupp.sub_apply,heq,heq',sub_self])
  obtain ⟨hi,hj⟩ := iso_of_zero W hD hN hle F heq'
  have hh : w.f.f (l.f F.val) = w.g.f (r.f F.val) := by
    rw [← Scheme.Hom.comp_apply,comm,Scheme.Hom.comp_apply]
  rw [← hfy]
  exact ⟨hj,_,hgood,hh,hi⟩

theorem gap_off_step (hp : p.Prime) (w : FaceStep S T u) (hu : 0 < u)
    {δ : ℝ} (hg : ∀ C : Curve S.s.X, C.Vertical S.s.π →
      ¬ Set.range C.f ⊆ FloorLocus S.s.B → degree C S.M ≠ 0 → δ ≤ degree C S.M)
    (C : Curve T.s.X) (hv : C.Vertical T.s.π) (hoff : ¬ Set.range C.f ⊆ FloorLocus T.s.B)
    (hn : degree C T.M ≠ 0) : δ ≤ degree C T.M := by
  let y := C.f (genericPoint C.T.S)
  have hy : y ∉ support T.C := by
    intro h
    apply hoff
    rw [← support_eq]
    rintro _ ⟨x,rfl⟩
    exact (genericPoint_specializes x).map C.f.continuous |>.mem_closed (supportClosed T.C) h
  obtain ⟨hi,x,hx,hxy,hj⟩ := iso_remainder hp (localWall w) hu
    (remainder S).1 (remainder S).2 w.transform.2.2 (remainder_trivial w) y hy
  have hxy' : w.f.f x = w.g.f y := hxy
  have hne : ∃ a b, (C.f ≫ w.g.f) a ≠ (C.f ≫ w.g.f) b := by
    by_contra hh
    push Not at hh
    obtain ⟨P,_,_,h⟩ := w.weight
    exact hn (degreeQPull (normal T) w.contraction.2.1.2.1 (weight T) h C hh)
  let B : Curve w.Z := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ w.g.f,by
    rw [Category.assoc,w.g.projective.2,C.overK],hne⟩
  change IsoAt w.f.f (w.f.f x) at hj
  obtain ⟨O,hO,hiso⟩ := hj
  have hB : B.f (genericPoint B.T.S) ∈ O := by
    change w.g.f y ∈ O
    rw [← hxy']; exact hO
  have : IsProper w.f.f := isProper_of_isProjectiveMorphism _ w.f.projective.1
  obtain ⟨a,ha⟩ := NV.liftCurveOverOpen B w.f.f O hB
  have ha' : a ≫ w.f.f = C.f ≫ w.g.f := ha
  have ha'' : a ≫ S.s.X.toSpec = C.T.toSpec := by
    rw [← w.f.projective.2,← Category.assoc,ha',Category.assoc,w.g.projective.2,C.overK]
  have ha''' : ∃ x y, a x ≠ a y := by
    obtain ⟨x,y,h⟩ := hne
    rw [← ha'] at h
    exact ⟨x,y,fun e => h (congrArg w.f.f e)⟩
  let E : Curve S.s.X := ⟨C.T,C.normal,C.dim,C.proper,a,ha'',ha'''⟩
  have hd : degree E S.M = degree C T.M := map_weight w (normal T) C a C.f ha'' C.overK ha'
  rw [← hd] at hn ⊢
  apply hg E _ _ hn
  · intro z z'
    have he : a ≫ S.s.π = C.f ≫ T.s.π := by
      rw [← w.«over».1,← w.«over».2,← Category.assoc,ha',Category.assoc]
    change (a ≫ S.s.π) z = (a ≫ S.s.π) z'
    rw [he]; exact hv _ _
  · intro he
    have ha0 : w.f.f (a (genericPoint C.T.S)) = w.f.f x := by
      rw [← Scheme.Hom.comp_apply,ha',hxy']; rfl
    have heq : x = a (genericPoint C.T.S) := iso_injective w.f ⟨O,hO,hiso⟩ ha0
    apply hx
    change x ∈ support S.C
    rw [support_eq]
    exact he ⟨_,heq.symm⟩

end BCHM.BPF.Face
end
