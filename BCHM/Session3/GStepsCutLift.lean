module

public import BCHM.Session3.GStepsCutRank
public import BCHM.Session3.GStepsNoExtraction
public import BCHM.Session3.GStepsSmallSteps
import BCHM.Session4.ExPullback
import BCHM.Session5.Small
import BCHM.Session5.MovNef
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-!
# Small factorializations of the normalized cuts

Both normalized adjoints and both scaling classes pull back to a
refinement of the comparison. A prime of either small factorialization
still gives a prime downstairs. The discrepancy inequality therefore
passes to the refinement with the same changing steps.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session4 SmallModels
variable {k : Type u} [Field k] [IsAlgClosed k] {W : Variety k} {X Y : Pair k}

structure Lift (X : Pair k) (π : X.X.S ⟶ W.S) (C : Divisor X.X) where
  proj : ProjectiveOver π
  Y : Variety k
  m : Modification Y X.X
  normal : IsNormal Y.S
  fac : QFactorial Y
  small : Small m
  D : Divisor Y
  H : Divisor Y
  adj : PullsTo m (X.K+X.B) D
  scale : PullsTo m C H

variable {π : X.X.S ⟶ W.S} {ρ : Y.X.S ⟶ W.S} {C : Divisor X.X} {C' : Divisor Y.X}

def Lift.model (A : Lift X π C) : CutModel W :=
  ⟨A.Y,A.m.f ≫ π,⟨IsProjectiveMorphism.comp A.m.projective.1 A.proj.1,
    by rw [Category.assoc,A.proj.2,A.m.projective.2]⟩,A.normal,A.fac,A.D,A.H⟩

theorem lift_exists {d : ℕ} (small : SmallFactorializations k d)
    (hπ : ProjectiveOver π) (hd : topologicalKrullDim X.X.S = d) (hc : RCartier C) :
    Nonempty (Lift X π C) := by
  obtain ⟨Y,m,hy,hf,hs⟩ := small hd X.K X.B X.pair
  obtain ⟨D,hD,_⟩ := pullbackExists X.pair.1.1 hy m _ X.pair.1.2.2
  obtain ⟨H,hH,_⟩ := pullbackExists X.pair.1.1 hy m _ hc
  exact ⟨⟨hπ,Y,m,hy,hf,hs,D,H,hD,hH⟩⟩

theorem Lift.nef (A : Lift X π C) {v : ℝ} (h : Nef π (X.K+X.B+v • C)) :
    Nef A.model.π (A.model.D+v • A.model.C) := by
  exact NV.nefOfRestriction X.pair.1.1 A.normal A.model.proj A.proj A.m.f rfl h
    (restrictsOfPull A.m X.pair.1.1 A.normal h.1
      (pullbackLinear A.m _ _ _ _ A.adj A.scale v))

theorem Lift.representative (A : Lift X π C) {v : ℝ} {L Γ : Divisor X.X}
    (hk : KltPair L Γ) (hb : Big π Γ) (he : NumEq π (L+Γ) (X.K+X.B+v • C)) :
    ∃ K B : Divisor A.model.X, KltPair K B ∧ Big A.model.π B ∧
      NumEq A.model.π (K+B) (A.model.D+v • A.model.C) := by
  obtain ⟨K,B,hk',_,_,hp,hbig,_⟩ := Session5.smallPair A.proj hk A.normal A.small
  have h := pullsSub A.m hp (pullbackLinear A.m _ _ _ _ A.adj A.scale v)
  exact ⟨K,B,hk',hbig hb,pullRCartier A.m X.pair.1.1 A.normal he.1 h,
    degreePullOfVertical A.m X.pair.1.1 A.normal he.1 h (· = 0) rfl he.2⟩

/-- An oriented comparison. The forward direction contracts but
does not extract. -/
structure Forward (s t : CutModel W) (change : Prop) (keep : W.S → Prop := fun _ => True) where
  V : Variety k
  a : Modification V s.X
  b : Modification V t.X
  normal : IsNormal V.S
  «over» : a.f ≫ s.π = b.f ≫ t.π
  right : ∀ E : Prime V, Order.coheight (b.f E.val) = 1 → Order.coheight (a.f E.val) = 1
  adj : SameTransform a b s.D t.D
  scale : SameTransform a b s.C t.C
  comp : ∃ M N, PullsTo a s.D M ∧ PullsTo b t.D N ∧ N ≤ M ∧
    (change → ∃ E : Prime V, N E < M E ∧ keep (s.π (a.f E.val)))

variable {s t : CutModel W} {change : Prop}

abbrev Forward.mark {keep : W.S → Prop} (F : Forward s t change keep) :
    BirationalContraction s.π :=
  ⟨t.X,t.normal,t.π,t.proj,F.V,F.normal,F.a,F.b,F.over,F.right⟩

def Forward.step {keep : W.S → Prop} (F : Forward s t change keep) (h : SmallMap F.mark) :
    Link s t :=
  ⟨F.V,F.a,F.b,⟨s.proj,t.proj,F.over,F.normal,s.normal,t.normal,s.fac,t.fac,
      fun E => ⟨h E,F.right E⟩⟩,F.adj,F.scale⟩

theorem Forward.link (F : Forward s t change) (h : SmallMap F.mark) :
    ∃ p : Link s t, p.improves change := by
  obtain ⟨M,N,hm,hn,hle,h'⟩ := F.comp
  refine ⟨F.step h,M,N,hm,hn,hle,fun hc e => ?_⟩
  obtain ⟨E,hE,_⟩ := h' hc
  exact hE.ne (congrArg (fun D : Divisor F.V => D E) e)

theorem links (S : ℕ → CutModel W) (changes : ℕ → Prop)
    (step : ∀ᶠ i in atTop, Nonempty (Forward (S i) (S (i+1)) (changes i))) :
    ∀ᶠ i in atTop, ∃ w : Link (S i) (S (i+1)), w.improves (changes i) := by
  let c (i) := (numericalLattice (S i).π (S i).proj (S i).normal).some
  apply eventual_small (fun i => (c i).rank)
  filter_upwards [step] with i hi
  obtain ⟨F⟩ := hi
  obtain ⟨h,h'⟩ := rank (S i).normal (S i).fac F.mark (S (i+1)).fac (c i) (c (i+1))
  exact ⟨h,fun e => F.link (h' e)⟩

private theorem refine_pair (g : Diagram X Y) (A : Lift X π C) (B : Lift Y ρ C') :
    ∃ (V : Variety k) (q : Modification V g.W) (a : Modification V A.Y)
      (b : Modification V B.Y), IsNormal V.S ∧ q.f ≫ g.a.f = a.f ≫ A.m.f ∧
        q.f ≫ g.b.f = b.f ≫ B.m.f := by
  obtain ⟨U,r,s,hu,he⟩ := commonModel X.pair.1.1 g.a A.m
  obtain ⟨V,t,b,hv,he'⟩ := commonModel Y.pair.1.1 (composeModification r g.b) B.m
  exact ⟨V,composeModification t r,composeModification t s,b,hv,
    by change (t.f ≫ r.f) ≫ _ = (t.f ≫ s.f) ≫ _; rw [Category.assoc,he,Category.assoc],
    (Category.assoc _ _ _).trans he'⟩

private theorem refined_pull {V : Variety k} (g : Diagram X Y) (A : Lift X π C)
    (q : Modification V g.W) (a : Modification V A.Y) (hv : IsNormal V.S)
    (he : q.f ≫ g.a.f = a.f ≫ A.m.f) {M : Divisor V} (hm : PullsTo q g.M M) :
    PullsTo a A.D M := by
  have hh := pullbackComposite g.a q (composeModification a A.m) he X.pair.1.1
    g.normal hv _ _ _ X.pair.1.2.2 g.source hm
  exact fun E => (pullCoeffComposite (b := a) (c := composeModification a A.m)
    rfl X.pair.1.1 A.normal X.pair.1.2.2 A.adj E _).mpr (hh E)

theorem forward_at {keep : W.S → Prop} (g : Diagram X Y) (A : Lift X π C) (B : Lift Y ρ C')
    (ho : g.a.f ≫ π = g.b.f ≫ ρ)
    (hr : ∀ E : Prime g.W, Order.coheight (g.b.f E.val) = 1 → Order.coheight (g.a.f E.val) = 1)
    (ht : SameTransform g.a g.b (X.K+X.B) (Y.K+Y.B))
    (hc : SameTransform g.a g.b C C') (hd : RCartier C) (hd' : RCartier C')
    (hch : change → ∃ E : Prime g.W, g.N E < g.M E ∧ keep (π (g.a.f E.val))) :
    Nonempty (Forward A.model B.model change keep) := by
  obtain ⟨V,q,a,b,hv,he,he'⟩ := refine_pair g A B
  have h₁ (E : Prime V) : g.a.f (q.f E.val) = A.m.f (a.f E.val) :=
    congrArg (fun f : V.S ⟶ X.X.S => f E.val) he
  have h₂ (E : Prime V) : g.b.f (q.f E.val) = B.m.f (b.f E.val) :=
    congrArg (fun f : V.S ⟶ Y.X.S => f E.val) he'
  have hq (E : Prime V) (h : Order.coheight (b.f E.val) = 1) :
      Order.coheight (g.b.f (q.f E.val)) = 1 := by
    rw [h₂]; exact B.small ⟨_,h⟩
  have tr {D : Divisor X.X} {G : Divisor Y.X} {D' : Divisor A.Y} {G' : Divisor B.Y}
      (h : SameTransform g.a g.b D G) (ha : PushesTo A.m D' D) (hb : PushesTo B.m G' G) :
      SameTransform a b D' G' := by
    intro E P Q hp hq'
    have hh := hq E (by rw [hq',Q.property])
    let R : Prime g.W := ⟨_,Resolution.coheight_one g.b Y.pair.1.1 _ hh⟩
    rw [ha ⟨_,A.small P⟩ P rfl,hb ⟨_,B.small Q⟩ Q rfl]
    exact h R _ _ ((h₁ E).trans (congrArg A.m.f hp)) ((h₂ E).trans (congrArg B.m.f hq'))
  refine ⟨⟨V,a,b,hv,?_,?_,tr ht (pullPush _ X.pair.1.1 A.normal X.pair.1.2.2 A.adj)
      (pullPush _ Y.pair.1.1 B.normal Y.pair.1.2.2 B.adj),
    tr hc (pullPush _ X.pair.1.1 A.normal hd A.scale) (pullPush _ Y.pair.1.1 B.normal hd' B.scale),?_⟩⟩
  · change a.f ≫ A.m.f ≫ π = b.f ≫ B.m.f ≫ ρ
    rw [← Category.assoc,← he,← Category.assoc b.f,← he',Category.assoc,ho,Category.assoc]
  · intro E hE
    have ht := hq E hE
    apply Resolution.coheight_one A.m X.pair.1.1
    exact (congrArg Order.coheight (h₁ E)).symm.trans
      (hr ⟨_,Resolution.coheight_one g.b Y.pair.1.1 _ ht⟩ ht)
  have hrM := pullRCartier _ X.pair.1.1 g.normal X.pair.1.2.2 g.source
  have hrN := pullRCartier _ Y.pair.1.1 g.normal Y.pair.1.2.2 g.target
  obtain ⟨M,N,hm,hn,hle,_⟩ := pull_comparison g.normal hrM hrN g.le
    (fun h : False => h.elim) q hv
  have hh := pullbackComposite g.b q (composeModification b B.m) he' Y.pair.1.1
    g.normal hv _ _ _ Y.pair.1.2.2 g.target hn
  refine ⟨M,N,refined_pull g A q a hv he hm,fun E =>
    (pullCoeffComposite (b := b) (c := composeModification b B.m) rfl Y.pair.1.1
      B.normal Y.pair.1.2.2 B.adj E _).mpr (hh E),hle,?_⟩
  intro h
  obtain ⟨E,hE,hk⟩ := hch h
  obtain ⟨F,hF,_⟩ := q.primeOver g.normal E
  refine ⟨F,?_,?_⟩
  · rw [pullPush q g.normal hv hrM hm E F hF,pullPush q g.normal hv hrN hn E F hF]
    exact hE
  · change keep (π (A.m.f (a.f F.val)))
    rw [← h₁,hF]
    exact hk

theorem forward (g : Diagram X Y) (A : Lift X π C) (B : Lift Y ρ C')
    (ho : g.a.f ≫ π = g.b.f ≫ ρ)
    (hr : ∀ E : Prime g.W, Order.coheight (g.b.f E.val) = 1 → Order.coheight (g.a.f E.val) = 1)
    (ht : SameTransform g.a g.b (X.K+X.B) (Y.K+Y.B))
    (hc : SameTransform g.a g.b C C') (hd : RCartier C) (hd' : RCartier C')
    (hch : change → g.N ≠ g.M) :
    Nonempty (Forward A.model B.model change) := by
  apply forward_at g A B ho hr ht hc hd hd'
  intro h
  by_contra hn
  apply hch h
  ext E
  exact le_antisymm (g.le E) (le_of_not_gt fun hh => hn ⟨E,hh,trivial⟩)

end BCHM.Graphs.Cuts
end
