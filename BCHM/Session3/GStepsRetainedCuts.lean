module

public import BCHM.Session3.GStepsWallStrict
public import BCHM.Session3.GStepsCutOpen
import BCHM.Session2.AdjunctionRestriction
import BCHM.Session4.DirShiftBase
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The normalized sequence over a retained point

Each link is a comparison on the same lower-dimensional varieties over
the original base. The wall parameter is unchanged. In particular its
scaled pullbacks agree as divisors in the chosen frames, both before
and after shrinking the ambient open.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session3 Session4 Inversion Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {U V W : Variety k} {s : Stage V} {P : Prime s.X}

structure Scaled (A : OpenReplacement s P) (N : PrimeNormalization P) extends Cut A N where
  C : Divisor N.T
  scale : ProperRestriction N.ν s.C C
  zero : s.C P = 0

theorem scaled_exists (hp : p.Prime) (hd : InRange p s.X) (A : OpenReplacement s P)
    (N : PrimeNormalization P) (hz : s.C P = 0) : Nonempty (Scaled A N) := by
  obtain ⟨T⟩ := cut_exists hp hd A N
  obtain ⟨C,hC⟩ := Adjunction.properReal s.pair.1.2.1.1 (generic_prime N).1
    s.C (realCartierOfFactorial s.fac _) hz
  exact ⟨⟨T,C,hC,hz⟩⟩

variable {f : W.S ⟶ U.S} {D : OpenSteps f} {z : U.S}
    {R : ∀ i, Prime (D.S i).stage.X} {i : ℕ}

def changes (D : OpenSteps f) (R : ∀ i, Prime (D.S i).stage.X) (i : ℕ) : Prop :=
  ∃ x ∈ (R i).locus, ¬IsoAt (D.w i).f.f ((D.w i).f.f x)

def base (D : OpenSteps f) (i : ℕ) {P : Prime (D.S i).stage.X}
    (N : PrimeNormalization P) : N.T.S ⟶ W.S :=
  N.ν ≫ (D.S i).stage.π ≫ (D.S i).j

variable {A : OpenReplacement (D.S i).stage (R i)}
    {B : OpenReplacement (D.S (i+1)).stage (R (i+1))}
    {N : PrimeNormalization (R i)} {T : PrimeNormalization (R (i+1))}

structure Step (D : OpenSteps f) (R : ∀ i, Prime (D.S i).stage.X) (i : ℕ)
    {A : OpenReplacement (D.S i).stage (R i)}
    {B : OpenReplacement (D.S (i+1)).stage (R (i+1))}
    {N : PrimeNormalization (R i)} {T : PrimeNormalization (R (i+1))}
    (X : Scaled A N) (Y : Scaled B T) where
  g : Diagram X.toCut.pair Y.toCut.pair
  «over» : g.a.f ≫ base D i N = g.b.f ≫ base D (i+1) T
  change : changes D R i → g.N ≠ g.M
  H : Divisor g.W
  G : Divisor g.W
  scale : PullsTo g.a X.C H
  scale' : PullsTo g.b Y.C G
  equal : g.M + D.r i • H = g.N + D.r i • G

theorem step_exists (hp : p.Prime) (hd : InRange p (D.S 0).stage.X)
    (hm : D.Marked z) (h : D.PrimeTrack z R)
    (u : OpenSteps.SingleStep (z := z) D R i A B)
    (X : Scaled A N) (T : PrimeNormalization (R (i+1))) :
    ∃ Y : Scaled B T, Nonempty (Step D R i X Y) := by
  have := u.isOpen
  let j := u.j
  let Q := Open.prime j (R (i+1))
  have hj : j ≫ (D.R i).X.toSpec = (D.S (i+1)).stage.X.toSpec := by
    rw [← (D.R i).proj.2,← (D.S i).overK,← Category.assoc (D.R i).π,
      ← Category.assoc,u.square,Category.assoc,(D.S (i+1)).overK,(D.S (i+1)).stage.proj.2]
  have hs : Q.locus ⊆ Set.range j := by
    apply Set.Subset.trans _ u.whole
    refine closure_minimal (Set.singleton_subset_iff.mpr ?_)
      (hm.closed.preimage ((D.R i).π ≫ (D.S i).j ≫ f).continuous)
    change (u.j ≫ (D.R i).π ≫ (D.S i).j ≫ f) (R (i+1)).val = z
    rw [← Category.assoc (D.R i).π,← Category.assoc,u.square,Category.assoc]
    exact h.projects (i+1)
  let M := extend j hj hs T
  let a := altered (D.S i).stage A.B A.pair
  let b := altered (D.R i) u.out.B u.out.pair
  let w : Wall a b (D.r i) := u.wall
  have hr : InRange p a.X := ⟨hd.1,(D.dimension_le i).trans_lt hd.2⟩
  have ht : InRange p b.X := ⟨hd.1,((dimensionOfModification w.g).trans
    (dimensionOfModification w.f).symm).trans_lt hr.2⟩
  obtain ⟨S⟩ := square_exists w N M (h.linked i).2.1 u.common
  obtain ⟨J,Γ,hΓ,⟨F⟩⟩ := S.outgoing hp ht (D.pos i) X.diff X.klt u.out.unit
  have hdiff := open_diff j hj hs T u.openCanonical u.openBoundary hΓ
  have hk : KltPair J Γ := by
    have h₁ : InRange p (D.S (i+1)).stage.X :=
      ⟨hd.1,(D.dimension_le (i+1)).trans_lt hd.2⟩
    have h₂ : Dlt (D.S (i+1)).stage.K ((R (i+1)).divisor+(B.B-(R (i+1)).divisor)) := by
      rw [add_sub_cancel]; exact B.pair
    exact (dltAdjunction hp h₁ _ _ h₂ hdiff.1 (D.S (i+1)).stage.fac T J Γ hdiff).2.1
      (by rw [add_sub_cancel]; exact Single.plt B)
  have hz : b.C Q = 0 := (w.scaling S.E _ _ S.left S.right).trans X.zero
  obtain ⟨C,hC⟩ := Adjunction.properReal b.pair.1.2.1.1 (generic_prime M).1
    b.C (realCartierOfFactorial b.fac _) hz
  have hC' : ProperRestriction T.ν (D.S (i+1)).stage.C C := by
    have he : (D.S (i+1)).stage.C = Open.divisor u.j (D.R i).C :=
      Finsupp.ext ((Open.proper u.j).mp u.openScale).2
    rw [he]
    apply open_proper
    rw [← extend_ν j hj hs]
    exact hC
  let Y : Scaled B T := ⟨⟨J,Γ,hdiff,hk⟩,C,hC',
    (((Open.proper j).mp u.openScale).2 _).trans hz⟩
  obtain ⟨H,G,hH,hG,he⟩ := F.scaled (D.pos i) X.zero X.scale hC
  refine ⟨Y,⟨⟨F.diagram hp A.unit X.klt hk,?_,F.changed hp A.unit,H,G,hH,hG,he⟩⟩⟩
  have hν : M.ν = T.ν ≫ u.j := extend_ν j hj hs T
  have hb : S.a.f ≫ N.ν ≫ (D.S i).stage.π = S.b.f ≫ (T.ν ≫ u.j) ≫ (D.R i).π :=
    S.over.trans (congrArg (fun l => S.b.f ≫ l ≫ (D.R i).π) hν)
  change S.a.f ≫ N.ν ≫ (D.S i).stage.π ≫ (D.S i).j =
      S.b.f ≫ T.ν ≫ (D.S (i+1)).stage.π ≫ (D.S (i+1)).j
  rw [← u.square]
  erw [Category.assoc T.ν u.j] at hb
  have hb' := congrArg (fun l => l ≫ (D.S i).j) hb
  erw [Category.assoc S.a.f,Category.assoc N.ν,Category.assoc S.b.f,
    Category.assoc T.ν,Category.assoc u.j] at hb'
  exact hb'

theorem trajectory (hp : p.Prime) (hd : InRange p (D.S 0).stage.X)
    (hm : D.Marked z) (h : D.PrimeTrack z R)
    (B : ∀ i, OpenReplacement (D.S i).stage (R i))
    (step : ∀ i, Nonempty (OpenSteps.SingleStep (z := z) D R i (B i) (B (i+1))))
    (N : ∀ i, PrimeNormalization (R i)) (hz : (D.S 0).stage.C (R 0) = 0) :
    ∃ S : ∀ i, Scaled (B i) (N i), ∀ i, Nonempty (Step D R i (S i) (S (i+1))) := by
  obtain ⟨X⟩ := scaled_exists hp hd (B 0) (N 0) hz
  let next (i : ℕ) (Y : Scaled (B i) (N i)) :=
    (step_exists hp hd hm h (Classical.choice (step i)) Y (N (i+1))).choose
  let S := Nat.rec (motive := fun i => Scaled (B i) (N i)) X next
  exact ⟨S,fun i =>
    (step_exists hp hd hm h (Classical.choice (step i)) (S i) (N (i+1))).choose_spec⟩

variable {X : Scaled A N} {Y : Scaled B T}

theorem Step.transform (l : Step D R i X Y)
    (he : ∀ E : Prime l.g.W, Order.coheight (l.g.b.f E.val) = 1 → l.g.N E = l.g.M E) :
    (∀ E : Prime l.g.W, Order.coheight (l.g.b.f E.val) = 1 → Order.coheight (l.g.a.f E.val) = 1) ∧
    SameTransform l.g.a l.g.b (X.L+X.Θ) (Y.L+Y.Θ) ∧ SameTransform l.g.a l.g.b X.C Y.C := by
  have hr : RCartier X.C := by
    obtain ⟨r,c,_,B,hB,_,e⟩ := restrictProper A.pair.1.2.1.1 X.scale
    exact ⟨r,c,B,fun i => (hB i).2.1,e⟩
  have ht : RCartier Y.C := by
    obtain ⟨r,c,_,B,hB,_,e⟩ := restrictProper B.pair.1.2.1.1 Y.scale
    exact ⟨r,c,B,fun i => (hB i).2.1,e⟩
  refine ⟨fun E hE => by_contra fun h' => (l.g.lt E h' hE).ne (he E hE),?_,?_⟩
  · intro E P Q hP hQ
    rw [← pullPush l.g.a N.normal l.g.normal X.klt.1.2.2 l.g.source _ _ hP,
      ← pullPush l.g.b T.normal l.g.normal Y.klt.1.2.2 l.g.target _ _ hQ]
    exact he E (by rw [hQ,Q.property])
  · intro E P Q hP hQ
    rw [← pullPush l.g.a N.normal l.g.normal hr l.scale _ _ hP,
      ← pullPush l.g.b T.normal l.g.normal ht l.scale' _ _ hQ]
    have h := congrArg (fun D : Divisor l.g.W => D E) l.equal
    rw [Finsupp.add_apply,Finsupp.add_apply,he E (by rw [hQ,Q.property]),
      Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul] at h
    exact (mul_left_cancel₀ (D.pos i).ne' (add_left_cancel h)).symm

end BCHM.Graphs.Cuts
end
