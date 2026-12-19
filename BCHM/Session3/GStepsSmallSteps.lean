module

public import BCHM.Session3.GStepsDecreases
public import BCHM.Session4.DirMarked
import BCHM.Session5.MovNef
import BCHM.Session4.ExPullback
import BCHM.Session1.Linear
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-!
# Consecutive small steps on normalized strata

All the models are over the same base. This applies to a stratum over
the retained point even though the ambient models are over shrinking
opens. Only the initial model needs a klt representative of the limit.
The graph construction follows Session4.DirTail, allowing equal
pullbacks at steps that miss the stratum.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Graphs.SmallModels
open Session1
variable {k : Type u} [Field k] {U V X Y : Variety k}

/-- The adjoint and the scaling direction on a small factorialization
of the normalized stratum. -/
structure CutModel (U : Variety k) where
  X : Variety k
  π : X.S ⟶ U.S
  proj : ProjectiveOver π
  normal : IsNormal X.S
  fac : QFactorial X
  D : Divisor X
  C : Divisor X

structure Link (s t : CutModel U) where
  W : Variety k
  a : Modification W s.X
  b : Modification W t.X
  graph : Directed.SmallGraph s.π t.π a b
  adj : SameTransform a b s.D t.D
  scale : SameTransform a b s.C t.C

variable {s t z : CutModel U}

def Link.improves (p : Link s t) (changed : Prop) : Prop :=
  ∃ L M : Divisor p.W, PullsTo p.a s.D L ∧ PullsTo p.b t.D M ∧ M ≤ L ∧ (changed → M ≠ L)

abbrev Link.mark (p : Link s t) : BirationalContraction s.π :=
  ⟨t.X,t.normal,t.π,t.proj,p.W,p.graph.normal,p.a,p.b,p.graph.over,
    fun E => (p.graph.small E).mpr⟩

theorem Link.small (p : Link s t) : SmallFactorial p.mark :=
  ⟨fun E => (p.graph.small E).mp,t.fac⟩

def Link.refl (s : CutModel U) : Link s s :=
  ⟨s.X,Modification.identity s.X,Modification.identity s.X,
    ⟨s.proj,s.proj,rfl,s.normal,s.normal,s.normal,s.fac,s.fac,fun _ => .rfl⟩,
    fun _ P Q h₁ h₂ => congrArg s.D (Subtype.ext (h₂.symm.trans h₁) : Q = P),
    fun _ P Q h₁ h₂ => congrArg s.C (Subtype.ext (h₂.symm.trans h₁) : Q = P)⟩

theorem Link.extend_all (p : Link s t) (w : Link t z) {changed : Prop} (hw : w.improves changed) :
    ∃ q : Link s z, Decreases p.mark q.mark t.D z.D changed ∧
      ∀ D G H, SameTransform p.a p.b D G → SameTransform w.a w.b G H →
        SameTransform q.a q.b D H := by
  obtain ⟨T,a,b,hT,he⟩ := commonModel t.normal p.b w.a
  let u := NV.chainMod a p.a
  let d := NV.chainMod b w.b
  have he' (F : Prime T) : p.b.f (a.f F.val) = w.a.f (b.f F.val) :=
    congrArg (fun f : T.S ⟶ t.X.S => f F.val) he
  have left (F : Prime T) (hF : Order.coheight (u.f F.val) = 1) :
      Order.coheight (p.b.f (a.f F.val)) = 1 :=
    (p.graph.small ⟨_,Resolution.coheight_one p.a s.normal _ hF⟩).mp hF
  have right (F : Prime T) (hF : Order.coheight (d.f F.val) = 1) :
      Order.coheight (w.a.f (b.f F.val)) = 1 :=
    (w.graph.small ⟨_,Resolution.coheight_one w.b z.normal _ hF⟩).mpr hF
  have hgraph : Directed.SmallGraph s.π z.π u d := by
    refine ⟨s.proj,z.proj,?_,hT,s.normal,z.normal,s.fac,z.fac,?_⟩
    · change (a.f ≫ p.a.f) ≫ s.π = (b.f ≫ w.b.f) ≫ z.π
      rw [Category.assoc,Category.assoc,p.graph.over,← w.graph.over,
        ← Category.assoc,← Category.assoc,he]
    · intro F
      constructor
      · intro hF
        have h' := left F hF
        rw [he' F] at h'
        exact (w.graph.small ⟨_,Resolution.coheight_one w.a t.normal _ h'⟩).mp h'
      · intro hF
        have h' := right F hF
        rw [← he' F] at h'
        exact (p.graph.small ⟨_,Resolution.coheight_one p.b t.normal _ h'⟩).mpr h'
  have tr {D : Divisor s.X} {G : Divisor t.X} {H : Divisor z.X}
      (h₁ : SameTransform p.a p.b D G) (h₂ : SameTransform w.a w.b G H) :
      SameTransform u d D H := by
    intro F P Q hP hQ
    have hp : Order.coheight (u.f F.val) = 1 := by rw [hP,P.property]
    have hq : Order.coheight (d.f F.val) = 1 := by rw [hQ,Q.property]
    let R : Prime t.X := ⟨_,left F hp⟩
    exact (h₂ ⟨_,Resolution.coheight_one w.b z.normal _ hq⟩ R Q (he' F).symm hQ).trans
      (h₁ ⟨_,Resolution.coheight_one p.a s.normal _ hp⟩ P R hP rfl)
  let q : Link s z := ⟨T,u,d,hgraph,tr p.adj w.adj,tr p.scale w.scale⟩
  obtain ⟨L,M,hl,hm,hle,hne⟩ := hw
  have hd := realCartierOfFactorial t.fac t.D
  have hd' := realCartierOfFactorial z.fac z.D
  obtain ⟨L',M',hl',hm',hle',hne'⟩ := pull_comparison w.graph.normal
    (Session4.pullRCartier _ t.normal w.graph.normal hd hl)
    (Session4.pullRCartier _ z.normal w.graph.normal hd' hm) hle hne b hT
  refine ⟨q,⟨T,a,Modification.identity T,hT,?_,L',M',
    pullbackComposite w.a b _ he.symm t.normal w.graph.normal hT _ _ _ hd hl hl',
    pullbackComposite w.b b _ ?_ z.normal w.graph.normal hT _ _ _ hd' hm hm',hle',hne'⟩,
    fun _ _ _ => tr⟩
  · exact (Category.id_comp u.f).symm
  · exact (Category.id_comp d.f).symm

theorem Link.extend (p : Link s t) (w : Link t z) {changed : Prop} (hw : w.improves changed) :
    ∃ q : Link s z, Decreases p.mark q.mark t.D z.D changed := by
  obtain ⟨q,hq,_⟩ := p.extend_all w hw
  exact ⟨q,hq⟩

theorem stops_of_links [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (S : ℕ → CutModel U) (K B : Divisor (S 0).X) (cover : Cover (S 0).π K)
    (hk : KltPair K B) (hb : Big (S 0).π B)
    (r : ℕ → ℝ) (t : ℝ) (ht : Tendsto r atTop (𝓝 t))
    (he : NumEq (S 0).π (K+B) ((S 0).D+t • (S 0).C))
    (hn : ∀ i, Nef (S i).π ((S i).D + r i • (S i).C))
    (changes : ℕ → Prop)
    (step : ∀ i, ∃ w : Link (S i) (S (i+1)), w.improves (changes i)) :
    ∀ᶠ i in atTop, ¬ changes i := by
  choose w hw using step
  let next (i : ℕ) (p : Link (S 0) (S i)) : Link (S 0) (S (i+1)) :=
    (p.extend (w i) (hw i)).choose
  let p (i : ℕ) : Link (S 0) (S i) := Nat.rec
    (motive := fun i => Link (S 0) (S i)) (Link.refl _) next i
  exact stops hp (S 0).proj (S 0).fac K B cover hk hb (S 0).D (S 0).C r t ht he
    (fun i => (p i).mark) (fun i => (p i).small) (fun i => (S i).D)
    (fun i => (S i).C) (fun i => (p i).adj) (fun i => (p i).scale) hn changes
    (fun i => ((p i).extend (w i) (hw i)).choose_spec)

/-- Restriction of a scaled nef divisor to the full stratum over the
original base. The ambient variety need only be projective over an
open subset of that base. -/
theorem nef_on_cut [IsAlgClosed k] (s : CutModel U) (j : V.S ⟶ U.S)
    [IsOpenImmersion j] (π : X.S ⟶ V.S) (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (f : s.X.S ⟶ X.S) (hf : ProjectiveOver f) (he : f ≫ π ≫ j = s.π)
    {D C : Divisor X} {r : ℝ}
    (hd : Restricts f D s.D) (hc : Restricts f C s.C) (hn : Nef π (D + r • C)) :
    Nef s.π (s.D + r • s.C) := by
  have hp : ProjectiveOver (f ≫ π) :=
    ⟨IsProjectiveMorphism.comp hf.1 hπ.1,by rw [Category.assoc,hπ.2,hf.2]⟩
  have hn' := NV.nefOfRestriction hx s.normal hp hπ f rfl hn (restrictLinear hd hc r)
  apply (nefCurveCriterion _ s.proj s.normal _ hn'.1).mpr
  intro A hA
  apply (nefCurveCriterion _ hp s.normal _ hn'.1).mp hn' A
  intro x y
  apply j.isOpenEmbedding.injective
  change ((f ≫ π) ≫ j) (A.f x) = ((f ≫ π) ≫ j) (A.f y)
  rw [Category.assoc,he]
  exact hA x y

end BCHM.Graphs.SmallModels
end
