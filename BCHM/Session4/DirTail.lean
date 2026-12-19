module

public import BCHM.Types.Directed
public import BCHM.Session5.DesModels
import BCHM.Session4.DirWall
import BCHM.Session4.DirRank
import BCHM.Session4.ExKltComparison
import BCHM.Session5.Twists
import BCHM.Session5.DesNef
import BCHM.Bridge
public import BCHM.Session4.DirMarked
import Mathlib.Order.Filter.AtTopBot.Basic
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective
import BCHM.Session1.Linear

/-! Transport of a limiting klt representative through the initial
segment and strict improvement of the unscaled adjoint at each step. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1
variable {k : Type u} [Field k] {U : Variety k} {s t : Stage U} {v : ℝ} (w : Wall s t v)

abbrev wallMark : BirationalContraction s.π where
  Y := t.X
  normal := t.pair.1.2.1.1
  ρ := t.π
  projective := t.proj
  W := w.W
  normalW := w.normal
  a := w.a
  b := w.b
  overBase := by rw [← w.left, ← w.right, ← Category.assoc, w.comm, Category.assoc]
  noExtraction := by
    intro E he
    apply Resolution.coheight_one w.f w.cf.2.1
    rw [← Scheme.Hom.comp_apply,w.comm,Scheme.Hom.comp_apply]
    exact w.small ⟨_,he⟩

theorem wall_small (hs : Small w.f) : SmallMap (wallMark w) := by
  intro E he
  change Order.coheight (w.b.f E.val) = 1
  apply Resolution.coheight_one w.g w.cg.2.1
  rw [← Scheme.Hom.comp_apply,← w.comm,Scheme.Hom.comp_apply]
  exact hs ⟨_,he⟩

theorem wall_canonical : SameTransform w.a w.b s.K t.K := by
  obtain ⟨K, _, h, g⟩ := w.canonical
  exact fun E P Q hp hq => (g Q E hq).symm.trans (h P E hp)

theorem wall_adj : SameTransform w.a w.b s.D t.D := by
  intro E P Q hp hq
  rw [Stage.D,Stage.D,Finsupp.add_apply,Finsupp.add_apply,wall_canonical w E P Q hp hq,
    w.boundary E P Q hp hq]

variable [IsAlgClosed k]

include w in
/-- Pullback comparison transports the klt perturbation, including
any positive rescaling used when the adjoint itself is big. -/
theorem push_limit (hv : 0 < v) {u c : ℝ} (hle : u ≤ v) (hc : 0 < c)
    (B : Divisor s.X) (hk : KltPair s.K B) (hb : Big s.π B)
    (he : RelLinEq s.π (s.K+B) (c • (s.D+u • s.C))) :
    ∃ G, KltPair t.K G ∧ Big t.π G ∧ RelLinEq t.π (t.K+G) (c • (t.D+u • t.C)) := by
  have hx := hk.1.1
  have hy := t.pair.1.2.1.1
  obtain ⟨G,hg,_⟩ := transformUnique hx (wallMark w) B
  have htr : SameTransform w.a w.b B G := hg
  have h₁ : SameTransform w.a w.b (s.K+B) (t.K+G) := by
    intro E P Q hp hq
    rw [Finsupp.add_apply,Finsupp.add_apply,wall_canonical w E P Q hp hq,htr E P Q hp hq]
  have h₂ : SameTransform w.a w.b (c • (s.D+u • s.C)) (c • (t.D+u • t.C)) := by
    intro E P Q hp hq
    simp only [Finsupp.smul_apply,Finsupp.add_apply,wall_adj w E P Q hp hq,w.scaling E P Q hp hq]
  obtain ⟨he',A,ha,hb'⟩ := Session5.transportRelation hx (wallMark w) he h₁ h₂
  have hrc := realCartierOfFactorial t.fac (t.K+G)
  refine ⟨G,⟨⟨hy,t.pair.1.2.1.2.1,hrc⟩,?_,?_⟩,bigTransform s.proj hx (wallMark w) _ _ hb hg,he'⟩
  · intro Q
    obtain ⟨E,hE⟩ := NV.liftPrime w.b hy Q
    let P : Prime s.X := ⟨_,(wallMark w).noExtraction E (by change Order.coheight (w.b.f E.val) = 1; rw [hE,Q.property])⟩
    rw [Finsupp.zero_apply,htr E P Q rfl hE]
    exact hk.2.1 P
  · obtain ⟨L,M,hl,hm,hLM⟩ := wall_effective w u hle hv
    refine Session4.kltFromComparison (wallMark w) _ _ hk t.K G t.pair.1.2.1.2.1
      (wall_canonical w) hrc (A+c • L) (A+c • M) ?_ ?_
      (add_le_add_right (smul_le_smul_of_nonneg_left hLM hc.le) A)
    · simpa only [sub_add_cancel] using pullbackLinear w.a _ _ _ _ ha hl c
    · simpa only [sub_add_cancel] using pullbackLinear w.b _ _ _ _ hb' hm c

theorem strict_wall (hv : 0 < v) :
    ∃ L M, PullsTo w.a s.D L ∧ PullsTo w.b t.D M ∧ M < L := by
  obtain ⟨_,_,L,M,_,_,hl,hm,hle,_⟩ := wall_difference w 0 hv
  refine ⟨L,M,hl,hm,hle.lt_of_ne ?_⟩
  rintro rfl
  have hx := s.pair.1.2.1.1
  have hy := t.pair.1.2.1.1
  have hd := realCartierOfFactorial s.fac s.D
  have ht := realCartierOfFactorial t.fac t.D
  have hc := Session4.pullRCartier w.a hx w.normal hd hl
  have hres : Restricts w.a.f s.D M := by
    generalize h : s.D = D at hl hd ⊢
    obtain ⟨n,z,A,hA,rfl⟩ := hd
    choose G hG _ _ using fun i => pullbackExists hx w.normal w.a (A i) (realCartier (hA i))
    exact ⟨n,z,A,G,fun i => restrict_pull w.a w.normal hx (hA i) (hG i),rfl,
      NV.equalPulls hx w.normal ⟨n,z,A,hA,rfl⟩ hl (NV.pullsSum w.a hG z Finset.univ)⟩
  have hn (C : Curve w.W) (hv : C.Vertical (w.a.f ≫ w.f.f)) : 0 ≤ degree C M := by
    rcases NV.degreeAlong w.b hy w.normal _ w.g.f (𝟙 w.Z.S)
      (by rw [Category.comp_id,w.comm]) ht hm C hv with h|⟨C',hv',h⟩
    · exact h.ge
    rw [h]
    have hp : 0 ≤ C'.cls t.D := by
      by_cases h0 : C'.cls = 0
      · simp [h0]
      exact ((ampleConeCriterion _ w.g.projective hy _ ht).mp w.pos _ (curve_mem hv') h0).le
    simpa [Curve.cls,ht] using hp
  obtain ⟨H,hH,hnon,_⟩ := w.rank
  apply hnon
  rw [NumEq,sub_zero]
  refine ⟨hH,fun C hv => ?_⟩
  by_contra hdeg
  have hne : C.cls ≠ 0 := fun hz => hdeg (by simpa [Curve.cls,hH] using congrFun hz H)
  have hneg := realCartierOfFactorial s.fac (-s.D)
  have hpos := (ampleConeCriterion _ w.f.projective hx _ hneg).mp w.neg _ (curve_mem hv) hne
  have hC : C.cls ∈ ConeOn w.f.f (Set.range w.a.f) := by
    rw [Set.range_eq_univ.mpr (Resolution.surjective w.a)]
    exact curve_mem hv
  obtain ⟨β,hβ,hpush⟩ := pushClosedCone hx w.normal _ w.f.projective _ w.a.projective C.cls hC
  have hn' := (cone_nonneg hc hn hβ).trans_eq (hpush _ _ hres)
  simp only [Curve.cls,ite_eq_left hneg,Session4.degreeNeg hx C hd] at hpos
  simp only [Curve.cls,ite_eq_left hd] at hn'
  exact hpos.not_ge (neg_nonpos.mpr hn')

end BCHM.Directed
end

/-!
# The markings on a tail of flips never repeat

Record a normal graph of the composite and refine it at every step.
Strict inequality of the unscaled adjoint pullbacks persists under
refinement. If two marked endpoints coincided, the intervening graph
would factor through the given isomorphism and the two pullbacks
would agree.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Directed
open Session1

variable {k : Type u} [Field k] {U X Y W : Variety k} {s t z y : Stage U} {v : ℝ}

structure Path (s t : Stage U) where
  W : Variety k
  a : Modification W s.X
  b : Modification W t.X
  graph : SmallGraph s.π t.π a b
  adj : SameTransform a b s.D t.D
  scale : SameTransform a b s.C t.C

abbrev Path.mark (p : Path s t) : BirationalContraction s.π :=
  ⟨t.X,p.graph.image,t.π,t.proj,p.W,p.graph.normal,p.a,p.b,p.graph.over,
    fun E => (p.graph.small E).mpr⟩

theorem Path.small (p : Path s t) : SmallFactorial p.mark :=
  ⟨fun E => (p.graph.small E).mp,t.fac⟩

def Path.refl (s : Stage U) : Path s s where
  W := s.X
  a := Modification.identity s.X
  b := Modification.identity s.X
  graph := ⟨s.proj,s.proj,rfl,s.pair.1.2.1.1,s.pair.1.2.1.1,s.pair.1.2.1.1,s.fac,s.fac,fun _ => .rfl⟩
  adj := fun _ P Q h₁ h₂ => congrArg s.D (Subtype.ext (h₂.symm.trans h₁) : Q = P)
  scale := fun _ P Q h₁ h₂ => congrArg s.C (Subtype.ext (h₂.symm.trans h₁) : Q = P)

def Improves (p : Path s t) (q : Path s z) : Prop :=
  ∃ a : Modification q.W p.W, a.f ≫ p.a.f = q.a.f ∧
    ∃ L M, PullsTo (NV.chainMod a p.b) t.D L ∧ PullsTo q.b z.D M ∧ M < L

private theorem pull_lt (a : Modification W X) (hw : IsNormal W.S) (hx : IsNormal X.S)
    {L M : Divisor X} (hl : RCartier L) (hm : RCartier M) (hlt : M < L) :
    ∃ L' M', PullsTo a L L' ∧ PullsTo a M M' ∧ M' < L' := by
  obtain ⟨L',hL,_,hp⟩ := pullbackExists hx hw a L hl
  obtain ⟨M',hM,_,hq⟩ := pullbackExists hx hw a M hm
  have he := effectivePullback a hx hw _ _ (realSub hl hm) (sub_nonneg.mpr hlt.le)
    (Session4.pullsSub a hL hM)
  refine ⟨L',M',hL,hM,(sub_nonneg.mp he).lt_of_ne fun h => hlt.ne ?_⟩
  ext P
  obtain ⟨E,hE⟩ := NV.liftPrime a hx P
  exact (hq P E hE).symm.trans ((congrArg (fun D : Divisor W => D E) h).trans (hp P E hE))

theorem Improves.trans {p : Path s t} {q : Path s z} {d : Path s y}
    (hp : Improves p q) (hq : Improves q d) : Improves p d := by
  obtain ⟨a,ha,L,M,hl,hm,hlt⟩ := hp
  obtain ⟨b,hb,N,R,hn,hr,hlt'⟩ := hq
  have ht := t.pair.1.2.1.1
  have hz := z.pair.1.2.1.1
  have hd := realCartierOfFactorial t.fac t.D
  have hd' := realCartierOfFactorial z.fac z.D
  obtain ⟨L',M',hl',hm',hlt''⟩ := pull_lt b d.graph.normal q.graph.normal
    (Session4.pullRCartier _ ht q.graph.normal hd hl)
    (Session4.pullRCartier _ hz q.graph.normal hd' hm) hlt
  have he := pullbackComposite q.b b (NV.chainMod b q.b) rfl hz q.graph.normal
    d.graph.normal _ _ _ hd' hm hm'
  obtain rfl := NV.equalPulls hz d.graph.normal hd' hn he
  refine ⟨NV.chainMod b a,?_,L',R,?_,hr,hlt'.trans hlt''⟩
  · change (b.f ≫ a.f) ≫ p.a.f = _
    rw [Category.assoc,ha,hb]
  · exact pullbackComposite (NV.chainMod a p.b) b _ (Category.assoc _ _ _).symm ht
      q.graph.normal d.graph.normal _ _ _ hd hl hl'

variable [IsAlgClosed k]

/-- Extend a tail graph by one small wall. -/
theorem Path.step (p : Path s t) (w : Wall t z v) (hv : 0 < v) (hs : Small w.f) :
    ∃ q : Path s z, Improves p q := by
  have ht := t.pair.1.2.1.1
  have hz := z.pair.1.2.1.1
  obtain ⟨T,a,b,hT,he⟩ := commonModel ht p.b w.a
  let u := NV.chainMod a p.a
  let d := NV.chainMod b w.b
  have he' (F : Prime T) : p.b.f (a.f F.val) = w.a.f (b.f F.val) :=
    congrArg (fun f : T.S ⟶ t.X.S => f F.val) he
  have left (F : Prime T) (hF : Order.coheight (u.f F.val) = 1) :
      Order.coheight (p.b.f (a.f F.val)) = 1 :=
    (p.graph.small ⟨_,Resolution.coheight_one p.a p.graph.source _ hF⟩).mp hF
  have right (F : Prime T) (hF : Order.coheight (d.f F.val) = 1) :
      Order.coheight (w.a.f (b.f F.val)) = 1 :=
    (wallMark w).noExtraction ⟨_,Resolution.coheight_one w.b hz _ hF⟩ hF
  have hgraph : SmallGraph s.π z.π u d := by
    refine ⟨s.proj,z.proj,?_,hT,p.graph.source,hz,s.fac,z.fac,?_⟩
    · have hbase : w.a.f ≫ t.π = w.b.f ≫ z.π := (wallMark w).overBase
      change (a.f ≫ p.a.f) ≫ s.π = (b.f ≫ w.b.f) ≫ z.π
      rw [Category.assoc,Category.assoc,p.graph.over,← hbase,← Category.assoc,← Category.assoc,he]
    · intro F
      constructor
      · intro hF
        have h' := left F hF
        rw [he' F] at h'
        exact wall_small w hs ⟨_,Resolution.coheight_one w.a ht _ h'⟩ h'
      · intro hF
        have h' := right F hF
        rw [← he' F] at h'
        exact (p.graph.small ⟨_,Resolution.coheight_one p.b ht _ h'⟩).mpr h'
  have tr {D : Divisor s.X} {G : Divisor t.X} {H : Divisor z.X}
      (h₁ : SameTransform p.a p.b D G) (h₂ : SameTransform w.a w.b G H) :
      SameTransform u d D H := by
    intro F P Q hP hQ
    have hp : Order.coheight (u.f F.val) = 1 := by rw [hP,P.property]
    have hq : Order.coheight (d.f F.val) = 1 := by rw [hQ,Q.property]
    let R : Prime t.X := ⟨_,left F hp⟩
    exact (h₂ ⟨_,Resolution.coheight_one w.b hz _ hq⟩ R Q (he' F).symm hQ).trans
      (h₁ ⟨_,Resolution.coheight_one p.a p.graph.source _ hp⟩ P R hP rfl)
  let q : Path s z := ⟨T,u,d,hgraph,tr p.adj (wall_adj w),tr p.scale w.scaling⟩
  obtain ⟨L,M,hl,hm,hlt⟩ := strict_wall w hv
  have hd := realCartierOfFactorial t.fac t.D
  have hd' := realCartierOfFactorial z.fac z.D
  obtain ⟨L',M',hl',hm',hlt'⟩ := pull_lt b hT w.normal
    (Session4.pullRCartier _ ht w.normal hd hl)
    (Session4.pullRCartier _ hz w.normal hd' hm) hlt
  exact ⟨q,a,rfl,L',M',
    pullbackComposite w.a b _ he.symm ht w.normal hT _ _ _ hd hl hl',
    pullbackComposite w.b b _ rfl hz w.normal hT _ _ _ hd' hm hm',hlt'⟩

omit [IsAlgClosed k] in
private def iso_mod (a : Modification W X) (b : Modification W Y)
    (i : X.S ≅ Y.S) (hi : a.f ≫ i.hom = b.f) : Modification X Y where
  f := i.hom
  projective := by
    have := epi_modification a
    exact ⟨IsProjectiveMorphism.of_iso (Iso.refl _) i (by simp [Modification.identity])
      (Modification.identity X).projective.1, by
      rw [← cancel_epi a.f,← Category.assoc,hi,b.projective.2,a.projective.2]⟩
  pull := b.pull.trans a.pull.symm
  generic := by
    have he : Spec.map (CommRingCat.ofHom a.pull.symm.toRingHom) ≫
        W.S.fromSpecStalk (genericPoint W.S) ≫ a.f = X.S.fromSpecStalk (genericPoint X.S) := by
      rw [a.generic,← Category.assoc,← Spec.map_comp]
      have he' : CommRingCat.ofHom a.pull.toRingHom ≫ CommRingCat.ofHom a.pull.symm.toRingHom =
          𝟙 X.S.functionField := by
        apply CommRingCat.hom_ext
        exact RingHom.ext fun z => by simp; rfl
      rw [he']
      exact (Modification.identity X).generic.symm.trans (Category.comp_id _)
    rw [← he,Category.assoc,Category.assoc,hi,b.generic,← Category.assoc,← Spec.map_comp]
    rfl

omit [IsAlgClosed k] in
private theorem iso_impossible {p : Path s t} {q : Path s z}
    (a : Modification q.W p.W) (ha : a.f ≫ p.a.f = q.a.f)
    (i : t.X.S ≅ z.X.S) (hi : (a.f ≫ p.b.f) ≫ i.hom = q.b.f)
    {L M : Divisor q.W} (hl : PullsTo (NV.chainMod a p.b) t.D L)
    (hm : PullsTo q.b z.D M) (hlt : M < L) : False := by
  let u := NV.chainMod a p.b
  let m := iso_mod u q.b i hi
  have ht := t.pair.1.2.1.1
  have hz := z.pair.1.2.1.1
  have hd := realCartierOfFactorial z.fac z.D
  obtain ⟨N,hn,_⟩ := pullbackExists hz ht m _ hd
  have he : N = t.D := by
    ext P
    obtain ⟨F,hF⟩ := NV.liftPrime u ht P
    have h₁ : Order.coheight (p.b.f (a.f F.val)) = 1 :=
      show Order.coheight (u.f F.val) = 1 by rw [hF,P.property]
    let E : Prime p.W := ⟨_,Resolution.coheight_one p.b ht _ h₁⟩
    let R : Prime s.X := ⟨_,(p.graph.small E).mpr h₁⟩
    have hr : q.a.f F.val = R.val := congrArg (fun f : q.W.S ⟶ s.X.S => f F.val) ha.symm
    let Q : Prime z.X := ⟨_,(q.graph.small F).mp (by rw [hr,R.property])⟩
    have hq : m.f P.val = Q.val := by
      rw [← hF,← Scheme.Hom.comp_apply,show u.f ≫ m.f = q.b.f from hi]
    exact (NV.pullPush m hz hn Q P hq).trans
      ((q.adj F R Q hr rfl).trans (p.adj E R P rfl hF).symm)
  subst N
  exact hlt.ne (NV.equalPulls hz q.graph.normal hd hm
    (pullbackComposite m u q.b hi hz ht q.graph.normal _ _ _ hd hn hl))

omit [IsAlgClosed k] in
theorem Improves.no_repeat {p : Path s t} {q : Path s z} (h : Improves p q)
    (ψ : BirationalContraction s.π) (hp : SameMarking p.mark ψ)
    (hq : SameMarking q.mark ψ) : False := by
  obtain ⟨a,ha,L,M,hl,hm,hlt⟩ := h
  obtain ⟨i,_,T,b,c,hb,hc⟩ := hp
  obtain ⟨j,_,T',d,e,hd,he⟩ := hq
  change b.f ≫ p.a.f = c.f ≫ ψ.a.f at hb
  change d.f ≫ q.a.f = e.f ≫ ψ.a.f at hd
  change b.f ≫ p.b.f ≫ i.hom = c.f ≫ ψ.b.f at hc
  change d.f ≫ q.b.f ≫ j.hom = e.f ≫ ψ.b.f at he
  obtain ⟨S,u,w,_,hs⟩ := commonModel ψ.normalW c e
  have hu : u.f ≫ b.f = (w.f ≫ d.f) ≫ a.f := by
    apply NV.cancelMod p.a (NV.chainMod u b) (NV.chainMod (NV.chainMod w d) a)
    change (u.f ≫ b.f) ≫ p.a.f = ((w.f ≫ d.f) ≫ a.f) ≫ p.a.f
    rw [Category.assoc,hb,← Category.assoc,hs,Category.assoc (w.f ≫ d.f),ha,Category.assoc w.f d.f,hd,
      Category.assoc]
  have h' : (a.f ≫ p.b.f) ≫ i.hom = q.b.f ≫ j.hom := by
    have := epi_modification (NV.chainMod w d)
    rw [← cancel_epi (NV.chainMod w d).f]
    change (w.f ≫ d.f) ≫ (a.f ≫ p.b.f) ≫ i.hom = (w.f ≫ d.f) ≫ q.b.f ≫ j.hom
    rw [Category.assoc a.f,← Category.assoc,← hu,Category.assoc,hc,← Category.assoc,hs,
      Category.assoc w.f d.f,he,Category.assoc]
  apply iso_impossible a ha (i ≪≫ j.symm) _ hl hm hlt
  rw [Iso.trans_hom,Iso.symm_hom,← Category.assoc,h',Category.assoc,Iso.hom_inv_id,Category.comp_id]

theorem tail_paths (r : Run U) (j : ℕ) (hj : ∀ i ≥ j, Small (r.w i).f) :
    ∃ p : ∀ n : ℕ, Path (r.s j) (r.s (j+n)),
      ∀ n m, n < m → Improves (p n) (p m) := by
  let next (n : ℕ) (p : Path (r.s j) (r.s (j+n))) : Path (r.s j) (r.s (j+(n+1))) :=
    (p.step (r.w (j+n)) (r.pos _) (hj _ (Nat.le_add_right _ _))).choose
  let p (n : ℕ) : Path (r.s j) (r.s (j+n)) := Nat.rec
    (motive := fun n => Path (r.s j) (r.s (j+n))) (Path.refl _) next n
  have hstep (n : ℕ) : Improves (p n) (p (n+1)) :=
    ((p n).step (r.w (j+n)) (r.pos _) (hj _ (Nat.le_add_right _ _))).choose_spec
  refine ⟨p,fun n m h => ?_⟩
  induction h with
  | refl => exact hstep n
  | @step m _ ih => exact ih.trans (hstep m)

end BCHM.Directed
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

namespace Directed

variable [alg : IsAlgClosed k]
include alg

open Session1

omit alg in
private theorem scaled_cartier (r : Run U) (i : ℕ) (t : ℝ) :
    RCartier ((r.s i).D + t • (r.s i).C) := by
  have hd : RCartier (r.s i).D := (r.s i).pair.1.2.1.2.2
  have hc := realSub (r.w i).nef.1 hd
  rw [add_sub_cancel_left] at hc
  have hc' := realSmul hc (r.u i)⁻¹
  rw [inv_smul_smul₀ (r.pos i).ne'] at hc'
  exact realAdd hd (realSmul hc' t)

/-- Descend pseudo-effectivity through one earlier wall using the effective
difference on its normal graph. -/
private theorem previous_pseudo (r : Run U)
    (i : ℕ) (t : ℝ) (hle : t ≤ r.u i)
    (h : PseudoEffective (r.s (i+1)).π ((r.s (i+1)).D + t • (r.s (i+1)).C)) :
    PseudoEffective (r.s i).π ((r.s i).D + t • (r.s i).C) := by
  let w := r.w i
  obtain ⟨D, G, hd, hg, hle⟩ :=
    Directed.wall_effective w t hle (r.pos i)
  have hx := (r.s i).pair.1.2.1.1
  have hy := (r.s (i+1)).pair.1.2.1.1
  have hc := scaled_cartier r i t
  have hpull := (birationalPositivity _ (r.s (i+1)).proj hy w.b w.normal _ _ h.1 hg).2.mp h
  have hover : w.a.f ≫ (r.s i).π = w.b.f ≫ (r.s (i+1)).π := by
    rw [← w.left, ← w.right, ← Category.assoc, w.comm, Category.assoc]
  apply (birationalPositivity _ (r.s i).proj hx w.a w.normal _ _ hc hd).2.mpr
  rw [hover]
  constructor
  · obtain ⟨F, hf, hF, _⟩ := pullbackExists hx w.normal w.a _ hc
    have he : D = F := Finsupp.ext fun E =>
      (pullbackCoeffUnique hx w.normal w.a E _ hc).unique (hd E) (hf E)
    exact he.symm ▸ hF
  · intro A ha ε hε
    obtain ⟨L, hl, he⟩ := hpull.2 A ha ε hε
    exact ⟨L, hl, he.trans (add_le_add_left hle _)⟩

private theorem initial_pseudo (r : Run U) (j : ℕ) :
    PseudoEffective (r.s 0).π ((r.s 0).D + r.u j • (r.s 0).C) := by
  suffices ∀ i ≤ j, PseudoEffective (r.s i).π ((r.s i).D + r.u j • (r.s i).C) from
    this 0 (Nat.zero_le _)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    have hn := (r.w j).nef
    exact ⟨hn.1, fun A ha ε hε => ⟨_, hn.2 A ha ε hε, le_rfl⟩⟩
  | of_succ i hi ih =>
    exact previous_pseudo r i _ (r.mono hi.le) ih

theorem positive_limit (r : Run U)
    (hk : KltPair (r.s 0).K (r.s 0).B) (ha : Ample (r.s 0).π (r.s 0).C)
    (hn : ¬ PseudoEffective (r.s 0).π (r.s 0).D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ r.u i := by
  by_contra h
  apply hn
  refine ⟨hk.1.2.2, fun A hA ε hε => ?_⟩
  obtain ⟨η, hη, ho⟩ := ampleOpen _ (r.s 0).proj hk.1.1 A _ hA (ampleReal ha)
  obtain ⟨i, hi⟩ := not_forall.mp (fun hle => h ⟨ε * η, mul_pos hε hη, hle⟩)
  have ht : |-(r.u i / ε)| < η := by
    rw [abs_neg, abs_of_pos (div_pos (r.pos i) hε), div_lt_iff₀ hε, mul_comm]
    exact not_le.mp hi
  have hb := (initial_pseudo r i).2 _ (ho _ ht) ε hε
  rw [smul_add, neg_smul, smul_neg, smul_smul, mul_div_cancel₀ _ hε.ne',
    add_add_add_comm, add_neg_cancel, add_zero] at hb
  exact hb

end Directed
end BCHM
end
end
