module

public import BCHM.Session5.MovGeneral
public import BCHM.Session5.MovPoint
public import BCHM.Session5.MovPolar
public import BCHM.Session5.MovProbe
public import BCHM.Session5.MovThreshold
import BCHM.Session2.DilutionRegular
import BCHM.Session3.Crossings
import BCHM.Session4.ExDimension
import BCHM.Session5.Ample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Transfer the degree per branch order to an isomorphic polarized base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1 MovingJet
variable {k : Type u} [Field k] {X Z Y W U : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

lemma liftOrder (C : Curve Z) (b : W.S ⟶ Z.S) {w : W.S}
    (hb : IsIso (b.stalkMap w)) (hu : ∀ y, b y = b w → y = w)
    (f : C.T.S ⟶ W.S) (hf : f ≫ b = C.f)
    {Y : Variety k} (a : W.S ⟶ Y.S) (D : Curve Y) (hT : C.T = D.T)
    (hg : HEq (f ≫ a) D.f) {m n : ℕ} (h : pointOrder C (b w) m)
    (e : pointOrder D (a w) n) : m ≤ n := by
  obtain ⟨T,hn,hd,hp,g,hk,hg'⟩ := C
  change T.S ⟶ W.S at f
  obtain ⟨T',hn',hd',hp',g',hk',hg''⟩ := D
  change T = T' at hT
  subst T'
  change HEq (f ≫ a) g' at hg
  obtain rfl := eq_of_heq hg
  change f ≫ b = g at hf
  subst g
  obtain ⟨v,rfl,hv⟩ := h
  obtain ⟨v',rfl,hv'⟩ := e
  refine Finsupp.sum_le_sum_index ?_ (fun _ _ => monotone_id) (fun _ _ => rfl)
  intro P
  by_cases he : (f ≫ b) P.val = b w
  · have hw : f P.val = w := hu _ he
    have hi : IsIso (b.stalkMap (f P.val)) := by rw [hw]; exact hb
    have hm : pointIdeal b (f P.val) = maximalIdeal _ :=
      map_maximalIdeal_of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
    have hle : pointIdeal (f ≫ b) P.val ≤ maximalIdeal _ ^ v P :=
      Ideal.map_le_iff_le_comap.mpr ((hv P).2 he).1
    rw [pointIdealComp,hm] at hle
    apply ((hv' P).2 (congrArg a hw)).2
    intro t ht
    change ((f ≫ a).stalkMap P.val) t ∈ maximalIdeal _ ^ v P
    rw [Scheme.Hom.stalkMap_comp]
    exact hle (Ideal.mem_map_of_mem (f.stalkMap P.val).hom
      (show a.stalkMap (f P.val) t ∈ maximalIdeal _ from
        fun hu => ht (IsUnit.of_map (a.stalkMap (f P.val)).hom _ hu)))
  exact ((hv P).1 he).trans_le (Nat.zero_le _)

def BoundAt (π : X.S ⟶ U.S) (D : Divisor X) (x : X.S) (c : ℝ) : Prop :=
  ∀ C : Curve X, C.Vertical π → Meets C x →
    ∀ m : ℕ, pointOrder C x m → c*m < degree C D

set_option maxHeartbeats 1800000 in
theorem inducedOrder [IsAlgClosed k] [Uncountable k] {P : LimitProblem π ζ}
    {t : ℝ} (T : PositivePart P t) (G : Polarized ζ) (hm : Induced T G)
    {c : ℝ} (hc : 0 ≤ c)
    (h : VeryGeneral Z fun z => ∀ C : Curve Z, C.Vertical ζ → Meets C z →
      ∀ m, pointOrder C z m → ∀ d, GraphDegree G C d → c*m < d) :
    VeryGeneral T.C fun z => BoundAt T.b T.L z c := by
  obtain ⟨u,b,_,_,_,hb,hb',hu,_⟩ := hm
  obtain ⟨O,ho,hi⟩ := Resolution.iso_generic G.a
  obtain ⟨V,hv,hj⟩ := Resolution.iso_generic b
  have hg : u.hom ≫ T.C.toSpec = G.Y.toSpec := by
    rw [← T.projective.2,← Category.assoc,hb',G.projective.2]
  have hk : u.inv ≫ G.Y.toSpec = T.C.toSpec := by rw [← hg,u.inv_hom_id_assoc]
  have hs := Resolution.surjective G.a
  have hs' := Resolution.surjective b
  have hβ : Function.Surjective (b.f ≫ u.hom) := by
    intro y
    obtain ⟨x,hx⟩ := hs' (u.inv y)
    exact ⟨x,by rw [Scheme.Hom.comp_apply,hx,← Scheme.Hom.comp_apply,u.inv_hom_id];rfl⟩
  have h₁ := (h.inter (VeryGeneral.ofOpen O ⟨_,ho⟩)).pull G.a.f G.a.projective.2 hs.denseRange
  have h₂ := (VeryGeneral.ofOpen V ⟨_,hv⟩).pull b.f b.projective.2 hs'.denseRange
  apply ((h₁.inter h₂).push (b.f ≫ u.hom)
    (by rw [Category.assoc,hg,b.projective.2]) hβ.denseRange).imp
  rintro _ ⟨w,hw,rfl,⟨hz,ha⟩,hbv⟩ C hC ⟨x,hx⟩ m hmo
  have hu' (y : G.Y.S) : u.inv (u.hom y) = y := by
    rw [← Scheme.Hom.comp_apply,u.hom_inv_id];rfl
  have hu'' (y : T.C.S) : u.hom (u.inv y) = y := by
    rw [← Scheme.Hom.comp_apply,u.inv_hom_id];rfl
  have hβi : Function.Injective u.hom := Function.LeftInverse.injective hu'
  have hβj : Function.Injective u.inv := Function.LeftInverse.injective hu''
  let D : Curve G.Y := { C with
    f := C.f ≫ u.inv
    overK := by rw [Category.assoc,hk,C.overK]
    nonconstant := by obtain ⟨x,y,hxy⟩ := C.nonconstant; exact ⟨x,y,fun h => hxy (hβj h)⟩ }
  have hx' : D.f x = b.f w := by
    change u.inv (C.f x) = _
    rw [hx,Scheme.Hom.comp_apply,hu']
  have hη : D.f (genericPoint D.T.S) ∈ V :=
    ((genericPoint_specializes x).map D.f.continuous).mem_open V.isOpen (hx'.symm ▸ hbv)
  have := isProper_of_isProjectiveMorphism b.f b.projective.1
  obtain ⟨l,hl⟩ := liftCurveOverOpen D b.f V hη
  have hl' : l ≫ b.f ≫ u.hom = C.f := by
    rw [← Category.assoc,hl]
    change (C.f ≫ u.inv) ≫ u.hom = _
    rw [Category.assoc,u.inv_hom_id,Category.comp_id]
  have hlk : l ≫ G.W.toSpec = C.T.toSpec := by
    rw [← b.projective.2,← Category.assoc,hl]; exact D.overK
  obtain ⟨hb₁,hb₂⟩ := stalkAndFibre b.f V w hbv
  obtain ⟨ha₁,ha₂⟩ := stalkAndFibre G.a.f O w ha
  have hlx : l x = w := hb₂ _ (by rw [← Scheme.Hom.comp_apply,hl,hx'])
  have hln : ∃ x y, (l ≫ G.a.f) x ≠ (l ≫ G.a.f) y := by
    by_contra! hct
    have hc' (y : C.T.S) : l y = w :=
      ha₂ _ ((hct y x).trans (congrArg G.a.f hlx))
    obtain ⟨y,z,hyz⟩ := C.nonconstant
    apply hyz
    rw [← hl',Scheme.Hom.comp_apply,Scheme.Hom.comp_apply l _ z,hc',hc']
  let A : Curve Z := { C with
    f := l ≫ G.a.f
    overK := by rw [Category.assoc,G.a.projective.2,hlk]
    nonconstant := hln }
  have hvA : A.Vertical ζ := by
    have eq : A.f ≫ ζ = C.f ≫ T.b := by
      change (l ≫ G.a.f) ≫ ζ = _
      rw [Category.assoc,← G.compatible,← hb,hb'.symm,← Category.assoc b.f,← Category.assoc,hl']
    intro y z
    change (A.f ≫ ζ) y = (A.f ≫ ζ) z
    rw [eq]
    exact hC y z
  have hxa : A.f x = G.a.f w := congrArg G.a.f hlx
  have hηA : A.f (genericPoint A.T.S) ∈ O :=
    ((genericPoint_specializes x).map A.f.continuous).mem_open O.isOpen (hxa.symm ▸ ha)
  obtain ⟨n,hn⟩ := orderExists A (NR.closedImage G.a.f G.a.projective.2 w hw)
  have hβ' : IsIso ((b.f ≫ u.hom).stalkMap w) := by
    have hiso : IsIso (u.hom.stalkMap (b.f w)) := inferInstance
    rw [Scheme.Hom.stalkMap_comp]
    exact IsIso.comp_isIso' hiso hb₁
  have hmn : m ≤ n := liftOrder C (b.f ≫ u.hom) hβ' (fun y h => hb₂ y (hβi h))
    l hl' G.a.f A rfl HEq.rfl hmo hn
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) hc)
    (hz A hvA ⟨x,hxa⟩ n hn _ ?_)
  obtain ⟨M,hM⟩ := (degreeRestriction D G.L (ampleReal G.ample) G.normalY).1
  refine ⟨l,⟨rfl,O,hηA,hi⟩,M,?_,?_⟩
  · rw [← hb,hl]; exact hM
  · have he := mapDegRestriction G.normalY G.normalY T.stein.2.1 D D.overK hg hu
    rw [mapDegEval G.normalY G.normalY D D.overK hM] at he
    have hev : D.f ≫ u.hom = C.f := by rw [← hl,Category.assoc,hl']
    rw [hev] at he
    exact he

end BCHM.NV.MovingPlace
end

/-! Nefness after imposing a multiple of the fibre ideal. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1 MovingJet Bounded.Generation BB MovingTop
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Z Y U : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

lemma degreeScale (hx : IsNormal X.S) (C : Curve X) {D : Divisor X}
    (hd : RCartier D) (c : ℝ) : degree C (c • D) = c * degree C D := by
  simpa only [zero_add,degree_zero hx] using linearDegree hx C 0 D c realZero hd

set_option maxHeartbeats 1000000 in
lemma exceptionalEstimate (hζ : ProjectiveOver ζ) (hz : IsNormal Z.S)
    (a : Modification Y Z) (hy : IsNormal Y.S) {z : Z.S}
    (hc : IsClosed ({z} : Set Z.S)) {E : Divisor Y} (he : Cartier E)
    (he' : AmpleCartier a.f (-E)) (h : BB.PointFrames a z E)
    {D : Divisor Z} (hd : Ample ζ D) {m μ c : ℝ}
    (hμ : 0 < μ) (hc' : 0 < c) (hcm : c ≤ μ*m)
    (hb : BoundAt ζ D z m) (C : Curve Y) (hv : C.Vertical (a.f ≫ ζ)) :
    c * degree C E ≤ μ * mapDeg C (C.f ≫ a.f) D := by
  by_cases hca : C.Vertical a.f
  · have ha := ampleOfCartier he'
    have hle := (nefCurveCriterion a.f a.projective hy _ (ampleReal ha)).mp
      (Session5.nefOfAmple ha) C hca
    rw [← neg_one_smul ℝ E,degreeScale hy C (realCartier he),neg_one_mul] at hle
    rw [mapDegVertical hy C (f := C.f ≫ a.f) hca (ampleReal hd),mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hc'.le (neg_nonneg.mp hle)
  obtain ⟨i,hi,heq,hzero⟩ := exceptionalOrder a hy hc he h C hca
  let C' := pushCurve a C hca
  have hv' : C'.Vertical ζ := hv
  rw [heq]
  change _ ≤ μ * degree C' D
  by_cases hm : Meets C' z
  · calc
      _ ≤ μ * m * i := mul_le_mul_of_nonneg_right hcm (Nat.cast_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb C' hv' hm _ hi).le hμ.le
  rw [hzero hm,Nat.cast_zero,mul_zero]
  exact mul_nonneg hμ.le ((nefCurveCriterion _ hζ hz _ (ampleReal hd)).mp
    (Session5.nefOfAmple hd) C' hv')

set_option maxHeartbeats 1600000 in
theorem nefOfBound (hζ : ProjectiveOver ζ) (hz : IsNormal Z.S)
    (g : X.S ⟶ Z.S) (hg : g ≫ Z.toSpec = X.toSpec) (hx : IsNormal X.S)
    (q : Modification W X) (hw : IsNormal W.S) (hp : ProjectiveOver ((q.f ≫ g) ≫ ζ))
    (a : Modification Y Z) (hy : IsNormal Y.S) (r : W.S ⟶ Y.S)
    (hcomm : r ≫ a.f = q.f ≫ g)
    {z : Z.S} (hc : IsClosed ({z} : Set Z.S)) {E : Divisor Y} (he : Cartier E)
    (he' : AmpleCartier a.f (-E)) (h : BB.PointFrames a z E)
    {D : Divisor Z} (hd : Ample ζ D) {m μ c : ℝ}
    (hμ : 0 < μ) (hc' : 0 < c) (hcm : c ≤ μ*m)
    (hb : BoundAt ζ D z m) {P : Divisor X} {G F : Divisor W}
    (hdp : Restricts g D P) (hp' : RCartier P)
    (hG : PullsTo q P G) (hF : RestrictsCartier r E F) :
    Nef ((q.f ≫ g) ≫ ζ) (μ • G - c • F) := by
  have hr : r ≫ Y.toSpec = W.toSpec := by
    rw [← a.projective.2,← Category.assoc,hcomm,Category.assoc,hg,q.projective.2]
  obtain ⟨H,hH,hH',_⟩ := pullbackExists hx hw q P hp'
  obtain rfl := equalPulls hx hw hp' hG hH
  have hf := realCartier hF.2.1
  refine (nefCurveCriterion _ hp hw _ (realSub (realSmul hH' μ) (realSmul hf c))).mpr ?_
  intro C hv
  have hG' : degree C G = mapDeg C (C.f ≫ r ≫ a.f) D := by
    change mapDeg C C.f G = _
    rw [mapDegPull hw hw hx C C.overK hp' hG,mapDegRestriction hw hx hz C
      (by rw [Category.assoc,q.projective.2,C.overK]) hg hdp,Category.assoc,hcomm]
  have hF' : degree C F = mapDeg C (C.f ≫ r) E :=
    mapDegRestriction hw hw hy C C.overK hr
      ⟨1,fun _ => 1,fun _ => E,fun _ => F,fun _ => hF,by simp,by simp⟩
  rw [sub_eq_add_neg,← neg_smul,linearDegree hw C _ _ _ (realSmul hH' μ) hf,
    degreeScale hw C hH' μ,hG',hF',neg_mul,← sub_eq_add_neg,sub_nonneg]
  by_cases hn : ∃ x y, (C.f ≫ r) x ≠ (C.f ≫ r) y
  · let C' : Curve Y := { C with
      f := C.f ≫ r
      overK := by rw [Category.assoc,hr,C.overK]
      nonconstant := hn }
    have hv' : C'.Vertical (a.f ≫ ζ) := by
      intro x y
      change (r ≫ a.f ≫ ζ) (C.f x) = (r ≫ a.f ≫ ζ) (C.f y)
      rw [← Category.assoc,hcomm]
      exact hv x y
    have hh := exceptionalEstimate hζ hz a hy hc he he' h hd hμ hc' hcm hb C' hv'
    rw [← Category.assoc]
    exact hh
  · have hn' : ∀ x y, (C.f ≫ r) x = (C.f ≫ r) y := fun x y => by_contra fun h => hn ⟨x,y,h⟩
    rw [mapDegVertical hw C hn' (realCartier he),mapDegVertical hw C (f := C.f ≫ r ≫ a.f)
      (fun x y => congrArg a.f (hn' x y)) (ampleReal hd),mul_zero,mul_zero]

end BCHM.NV.MovingPlace
end

/-! Tie breaking on a single resolution, and the nef degree bound. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1 MovingJet
variable {k : Type u} [Field k] [IsAlgClosed k] {X Z U W : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

lemma overCoefficient {K Δ : Divisor X} (hk : KltPair K Δ)
    (v : Place X) (q : Modification W X) (b : Modification W v.T) (he : b.f ≫ v.a.f = q.f)
    (hw : IsNormal W.S) {L D : Divisor W} (hl : IsCanonical L) (hl' : PushesTo q L K)
    (hd : PullsTo q (K+Δ) (L+D)) {α : ℝ} (hdv : LogDiscrepancy v.a K Δ v.E α)
    (P : Prime W) (hp : b.f P.val = v.E.val) : 1-D P = α := by
  obtain ⟨M,hM,hM',hδ⟩ := hdv
  obtain ⟨N,⟨hN,hN'⟩,_⟩ := canonicalLift b v.normal hw M hM
  have hNL : N = L := (canonicalLift q hk.1.1 hw K hk.1.2.1).unique
    ⟨hN,PushesTo.compose he hk.1.1 v.normal hM' hN'⟩ ⟨hl,hl'⟩
  subst N
  obtain ⟨G,hG,hG',_⟩ := pullbackExists hk.1.1 v.normal v.a _ hk.1.2.2
  obtain ⟨R,hR,_,hpush⟩ := pullbackExists v.normal hw b _ hG'
  have hf := (hd P).unique ((pullCoeffComposite he hk.1.1 v.normal hk.1.2.2 hG P _).mp
    (hR P)) hk.1.1
  rw [Finsupp.add_apply,hN' v.E P hp,hpush v.E P hp,(hG _).unique hδ hk.1.1] at hf
  linarith

set_option maxHeartbeats 1500000 in
lemma weightedPlace {K Δ : Divisor X} {d : ℕ} (hk : KltPair K Δ)
    (g : X.S ⟶ Z.S) {z : Z.S} (v : Place X) (hv : g v.center = z)
    {t : v.T.S.presheaf.stalk v.E.val} (ht : pointIdeal v.a.f v.E.val = Ideal.span {t})
    (ht' : 0 < ord v.E (Graphs.germ v.T v.E.val t))
    {α : ℝ} (hdv : LogDiscrepancy v.a K Δ v.E α)
    (hα : α ≤ (↑(d+1 : ℕ) : ℝ) * ord v.E (Graphs.germ v.T v.E.val t))
    (q : Modification W X) (b : Modification W v.T) (he : b.f ≫ v.a.f = q.f)
    (hw : IsNormal W.S) {L D F : Divisor W} (hl : IsCanonical L) (hl' : PushesTo q L K)
    (hd : PullsTo q (K+Δ) (L+D)) (hf : FibreEquations (q.f ≫ g) z F) :
    ∃ Q, 0 < F Q ∧ 1-D Q ≤ (↑(d+1 : ℕ) : ℝ) * F Q := by
  obtain ⟨Q,hQ,_⟩ := b.primeOver v.normal v.E
  have hQ' := fibreOrder v.a b q he g v.normal hw hf v.E hv t ht Q hQ
  exact ⟨Q,lt_of_lt_of_le (by exact_mod_cast ht') hQ',
    (overCoefficient hk v q b he hw hl hl' hd hdv Q hQ).le.trans
    (hα.trans (mul_le_mul_of_nonneg_left hQ' (Nat.cast_nonneg _)))⟩

lemma crepantPush (q : Modification W X) (hx : IsNormal X.S)
    (hw : IsNormal W.S) {K Δ : Divisor X} {L D : Divisor W}
    (hl : PushesTo q L K) (hd : PullsTo q (K+Δ) (L+D)) : PushesTo q D Δ := by
  intro Q E he
  have hp := hd.pushesTo hx hw Q E he
  rw [Finsupp.add_apply,Finsupp.add_apply,hl Q E he] at hp
  exact add_left_cancel hp

set_option maxHeartbeats 1300000 in
lemma sncAugmented {Δ : Divisor X} (q : Modification W X) (g : X.S ⟶ Z.S)
    {z : Z.S} (hw : IsNormal W.S) {S : Closeds W.S}
    (hz : ∀ E : Prime W, q.f E.val ∈ support Δ ∨ g (q.f E.val) = z → E.val ∈ S)
    (hexc : ∀ w, ¬IsoAt q.f (q.f w) → w ∈ S) (hs : ∀ w, StrictAt W.S S w)
    {D C F : Divisor W} (hd : PushesTo q D Δ) (hc : ∀ E ∈ C.support, Exceptional q E)
    (hf : FibreEquations (q.f ≫ g) z F) (P : Prime W) (hp : 0 < F P)
    (δ c : ℝ) : ∀ x, SNCAt (D+C+δ • P.divisor+c • F) x := by
  intro x
  apply Session3.sncAtOfStrictAt finiteOrderSupport hw S _ _ x (hs x)
  simp only [support,Set.iUnion_subset_iff]
  intro Q hQ
  apply closure_minimal _ S.isClosed
  rw [Set.singleton_subset_iff]
  by_cases hi : IsoAt q.f (q.f Q.val)
  · have hcom := overIsoPrime q Q hi
    let A : Prime X := ⟨_,hcom⟩
    apply hz Q
    by_cases hF : F Q = 0
    · have hQP : Q ≠ P := fun h => hp.ne' ((congrArg F h).symm.trans hF)
      have hC : C Q = 0 := Finsupp.notMem_support_iff.mp (fun h => hc Q h hcom)
      have hΔ : Δ A ≠ 0 := by
        intro h0
        apply Finsupp.mem_support_iff.mp hQ
        simp only [Finsupp.add_apply,Finsupp.smul_apply,hd A Q rfl,h0,hC,hF,
          Prime.divisor,Finsupp.single_eq_of_ne hQP,smul_zero,add_zero]
      exact .inl (Set.mem_iUnion₂.mpr ⟨A,Finsupp.mem_support_iff.mpr hΔ,
        subset_closure (Set.mem_singleton _)⟩)
    · exact .inr ((fibreSupport hf).2 Q hF)
  exact hexc Q.val hi

set_option maxHeartbeats 2400000 in
theorem single {p : ℕ} [CharP k p] (hp : p.Prime)
    {d : ℕ} (hd : topologicalKrullDim X.S = ↑(d+1 : ℕ))
    (hπ : ProjectiveOver π) (hq : QFactorial X)
    (g : X.S ⟶ Z.S) (hg : Contraction g) (hζ : ProjectiveOver ζ) (hcomp : g ≫ ζ = π)
    {z : Z.S} (hz : IsClosed ({z} : Set Z.S)) (hne : genericPoint Z.S ≠ z)
    (x : X.S) (hx : IsClosed ({x} : Set X.S)) (hr : IsRegularLocalRing (X.S.presheaf.stalk x))
    (hx' : g x = z) {K Δ H A P : Divisor X} (hk : KltPair K Δ) (hh : H ≤ Δ)
    (ha : Ample π A) {D : Divisor Z} (hD : Ample ζ D) (hP : Restricts g D P)
    {m μ : ℝ} (hμ : 0 < μ) (hμm : (↑(d+1 : ℕ) : ℝ) ≤ μ*m) (hb : BoundAt ζ D z m) :
    ∃ (B : Divisor X) (v : Place X), H ≤ B ∧ Big π (B-H) ∧ BPF.OnlyPlace K B v ∧
      g v.center = z ∧ RelLinEq π (K+B) (K+Δ+A+μ • P) := by
  have hn := hk.1.1
  obtain ⟨v,t,α,hv,ht,ht',hα,hα'⟩ := pointProbe hk hd x hx hr
  obtain ⟨Y,a,E,hy,he,_,he',h⟩ := BB.pointModel (X := Z) z hz hne
  obtain ⟨W,q,b,r,S,hq',hr',hs,hw,hz',hex,hstrict⟩ := resolveFibre hp hπ hn Δ g hg a z hz hne v
  obtain ⟨F,hf,hf'⟩ := fibrePull a hy h he r hs
  rw [hr'] at hf'
  obtain ⟨hF,hF'⟩ := fibreSupport hf'
  have hπ' := overBase q hπ
  obtain ⟨L,⟨hL,hL'⟩,_⟩ := canonicalLift q hn hw K hk.1.2.1
  obtain ⟨M,hM,_,_⟩ := pullbackExists hn hw q _ hk.1.2.2
  let Γ := M-L
  have hΓ : PullsTo q (K+Δ) (L+Γ) := by simpa [Γ] using hM
  have hΓ' := crepantPush q hn hw hL' hΓ
  have hlt := Klt.bound hk.1 hk.2.2 q hw L Γ hL hL' hΓ
  obtain ⟨Q,hQ,hqv⟩ := weightedPlace hk g v (by rw [hv,hx']) ht ht' hα hα' q b hq'
    hw hL hL' hΓ hf'
  obtain ⟨A',hA,_,_⟩ := pullbackExists hn hw q A (ampleReal ha)
  obtain ⟨C,hc,hac,hlt',hc'⟩ := exceptionalCorrection hπ q hn hq hw ha hA hlt
  have hreg := Dilution.realCartierOnRegular hw (fun x => (hstrict x).1)
  obtain ⟨R,δ,c,hR,hδ,hc₀,hac',hle,hu⟩ := uniqueThreshold hπ' hw hreg hac hlt' hF
    ⟨Q,Finsupp.mem_support_iff.mpr hQ.ne'⟩
  let J := C+δ • R.divisor+c • F
  have hJ : 0 ≤ J := add_nonneg (add_nonneg hc
    (smul_nonneg hδ.le (primeNonneg R))) (smul_nonneg hc₀.le hF)
  have hcμ : c ≤ μ*m := by
    have hleQ := hle Q
    have hcQ : 0 ≤ C Q := hc Q
    have hδQ : 0 ≤ δ * R.divisor Q := mul_nonneg hδ.le (primeNonneg R Q)
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hleQ
    exact le_trans ((mul_le_mul_iff_left₀ hQ).mp (by linarith : c * F Q ≤
      (↑(d+1 : ℕ) : ℝ) * F Q)) hμm
  have hp' := realCartierOfFactorial hq P
  obtain ⟨G,hG,_,_⟩ := pullbackExists hn hw q P hp'
  have hπ'' : (q.f ≫ g) ≫ ζ = q.f ≫ π := by rw [Category.assoc,hcomp]
  have hnef := nefOfBound hζ hg.2.1 g hg.1.2 hn q hw (by rw [hπ''];exact hπ') a hy
    r hr' hz he he' h hD hμ hc₀ hcμ hb hP hp' hG hf
  rw [hπ''] at hnef
  let B := Γ+C+δ • R.divisor+c • F
  let N := A'-C-δ • R.divisor+(μ • G-c • F)
  have hN : Ample (q.f ≫ π) N := ampleAddNef _ hπ' hw _ _ hac' hnef
  have hsnc : ∀ x, SNCAt B x := sncAugmented q g hw hz' hex hstrict hΓ' hc' hf' R hR δ c
  have hsub := (sncSubLC L B ⟨hw,hL,hreg _⟩ hsnc).mpr hle
  have hpush : PushesTo q (B-J) Δ := by
    rw [show B-J = Γ by unfold B J; abel]
    exact hΓ'
  have hpull : PullsTo q (K+Δ+A+μ • P) (L+(B+N)) := by
    rw [show L+(B+N) = L+Γ+A'+μ • G by unfold B N; abel]
    have hsum := pullbackLinear q _ _ _ _ hΓ hA 1
    rw [one_smul,one_smul] at hsum
    exact pullbackLinear q _ _ _ _ hsum hG μ
  obtain ⟨Θ,hΘ,hb',honly,heq⟩ :=
    descendPlace hp hπ q hk hh hq hL' hsub hsnc hu hpush hJ hN hpull
  exact ⟨Θ,⟨W,hw,q,R⟩,hΘ,hb',honly,hF' R hR.ne',heq⟩

end BCHM.NV.MovingPlace
end

/-! Select one parameter independently of the closed point on the new base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
variable {k : Type u} [Field k] [IsAlgClosed k] [Uncountable k] {X Z U : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

lemma positiveDimensions (P : LimitProblem π ζ)
    (hd : topologicalKrullDim U.S < topologicalKrullDim Z.S) :
    ∃ d : ℕ, topologicalKrullDim X.S = ↑(d+1 : ℕ) := by
  have := isProper_of_isProjectiveMorphism P.f P.contraction.1.1
  have h := Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
    P.f P.f.continuous P.contraction.2.2.1 (Or.inl P.f.isClosedMap.specializingMap)
  have hu : 0 ≤ topologicalKrullDim U.S := by rw [dimensionNat U]; exact Nat.cast_nonneg _
  have hp := lt_of_lt_of_le (hu.trans_lt hd) h
  have hx := dimensionNat X
  generalize ((topologicalKrullDim X.S).unbotD 0).toNat = n at hx
  cases n with
  | zero => rw [hx,Nat.cast_zero] at hp; exact (lt_irrefl _ hp).elim
  | succ d => exact ⟨d,hx⟩

lemma baseDimension {P : LimitProblem π ζ} {t : ℝ} (T : PositivePart P t)
    (G : Polarized ζ) (h : Induced T G) : topologicalKrullDim T.C.S = topologicalKrullDim Z.S := by
  obtain ⟨u,b,_⟩ := h
  exact u.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm.trans
    ((Session4.dimensionOfModification b).symm.trans (Session4.dimensionOfModification G.a))

lemma generalRegular (X : Variety k) :
    VeryGeneral X fun x => IsRegularLocalRing (X.S.presheaf.stalk x) := by
  obtain ⟨O,ho,h⟩ := Applications.regularLocus X
  exact (VeryGeneral.ofOpen O ⟨_,ho⟩).imp fun x hx => (h x).mp hx

def Prepared {P : LimitProblem π ζ} {t : ℝ} (T : PositivePart P t) (η : ℝ)
    (z : T.C.S) : Prop :=
  BoundAt T.b T.L z (6 * (↑(((topologicalKrullDim X.S).unbotD 0).toNat) : ℝ) / η * t) ∧
    ∃ (K B : Divisor T.φ.Y) (v : Place T.φ.Y),
      TransformsTo T.φ P.K K ∧ (2*η) • T.H ≤ B ∧ Big T.φ.ρ (B-(2*η) • T.H) ∧ BPF.OnlyPlace K B v ∧
      T.g v.center = z ∧ RelLinEq T.φ.ρ (K+B) ((1+η/t) • T.D)

set_option maxHeartbeats 1800000 in
theorem prepare {p : ℕ} [CharP k p] (hp : p.Prime)
    {P : LimitProblem π ζ} (hd : topologicalKrullDim U.S < topologicalKrullDim Z.S)
    (S : MovingSequence P) {η : ℝ} (hη : 0 < η) (hm : (3*η) • P.H ≤ P.B)
    (hb : Big π (P.B - (3*η) • P.H)) {d : ℕ}
    (hX : topologicalKrullDim X.S = ↑(d+1 : ℕ))
    (i : ℕ)
    (hi : VeryGeneral Z fun z => ∀ C : Curve Z, C.Vertical ζ → Meets C z →
      ∀ m, pointOrder C z m → ∀ e, GraphDegree (S.G i) C e →
        (6*(↑(d+1 : ℕ) : ℝ)/η*S.t i)*m < e) :
    VeryGeneral (S.T i).C (Prepared (S.T i) η) := by
  let T := S.T i
  have ht : 0 < S.t i := T.pos
  have hdim : topologicalKrullDim T.φ.Y.S = ↑(d+1 : ℕ) :=
    (Session4.dimensionOfModification T.φ.b).symm.trans
      ((Session4.dimensionOfModification T.φ.a).trans hX)
  have hd' : 0 < topologicalKrullDim T.C.S := by
    rw [baseDimension T _ (S.map i)]
    exact lt_of_le_of_lt (by rw [dimensionNat U]; exact Nat.cast_nonneg _) hd
  obtain ⟨K,Δ,A,hframe,hk,hΔ,ha,heq⟩ := modelBoundary hp T hη hm hb
  have hh := inducedOrder T _ (S.map i) (by positivity : 0 ≤
    6*(↑(d+1 : ℕ) : ℝ)/η*S.t i) hi
  have hv := (generalRegular T.φ.Y).push T.g T.stein.1.2 T.stein.2.2.1.denseRange
  obtain ⟨B,hB,hcomb⟩ := hh.inter hv
  refine ⟨B,hB,fun z hz hz' => ?_⟩
  obtain ⟨hbound,x,hx,hgx,hr⟩ := hcomb z hz hz'
  have hne : genericPoint T.C.S ≠ z := by
    intro h
    have he (y : T.C.S) : y = z := (show z ⤳ y from h ▸ genericPoint_specializes y).mem_closed hz rfl
    have : Subsingleton T.C.S := ⟨fun y u => (he y).trans (he u).symm⟩
    exact hd'.not_ge (topologicalKrullDim_zero_of_discreteTopology _)
  have hm' : (↑(d+1 : ℕ) : ℝ) ≤ η/S.t i * (6*(↑(d+1 : ℕ) : ℝ)/η*S.t i) := by
    field_simp
    linarith
  obtain ⟨Θ,v,hΘ,hbig,honly,hzv,he⟩ := single hp hdim T.φ.projective T.model.1
    T.g T.stein T.projective T.comp hz hne x hx hr hgx hk hΔ ha T.ample T.pull
    (div_pos hη ht) hm' hbound
  have hn : ((topologicalKrullDim X.S).unbotD 0).toNat = d+1 := by
    exact_mod_cast ((dimensionNat X).symm.trans hX)
  refine ⟨?_,K,Θ,v,hframe,hΘ,hbig,honly,hzv,he.trans heq⟩
  rw [hn]
  exact hbound

end BCHM.NV.MovingPlace
end
