module
public import BCHM.Session3.GMainDiscard
public import BCHM.Session3.GMainFibre
import BCHM.Session3.FlipPositivity
import Mathlib.Order.Filter.AtTopBot.Basic

/-! An open scaling program over the point blowup. Consecutive discards
are bounded by a count on one model. The resulting sequence consists
only of walls meeting the distinguished fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
open Session1 Session3
variable {k : Type u} [Field k] {W U V X Y Z : Variety k}

theorem Shrink.refl (S : Spread W) : Shrink (S := S) S.stage S := by
  refine ⟨𝟙 _,𝟙 _,inferInstance,by simp,inferInstance,by simp,?_,?_,?_,?_⟩
  · ext x
    simp
  all_goals
    apply (Open.proper _).mpr
    exact ⟨realCartierOfFactorial S.stage.fac _,fun P => rfl⟩

theorem Shrink.trans {S T R : Spread W} {s : Stage S.B}
    (h : Shrink (S := S) s T) (h' : Shrink (S := T) T.stage R) :
    Shrink (S := S) s R := by
  obtain ⟨u,i,hu,he,hi,hiπ,hri,hK,hB,hC⟩ := h
  obtain ⟨v,j,hv,hf,hj,hjπ,hrj,hK',hB',hC'⟩ := h'
  have pr {A : Divisor s.X} {B : Divisor T.stage.X} {C : Divisor R.stage.X}
      (ha : ProperRestriction i A B) (hb : ProperRestriction j B C) :
      ProperRestriction (j ≫ i) A C := by
    refine (Open.proper _).mpr ⟨((Open.proper _).mp ha).1,fun P => ?_⟩
    rw [((Open.proper _).mp hb).2,((Open.proper _).mp ha).2,Open.prime_comp]
  refine ⟨v ≫ u,j ≫ i,inferInstance,by rw [Category.assoc,he,hf],inferInstance,
    by rw [Category.assoc,hiπ,← Category.assoc,hjπ,Category.assoc],?_,
    pr hK hK',pr hB hB',pr hC hC'⟩
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨R.stage.π y,congrArg (fun a : R.stage.X.S ⟶ S.B.S => a y)
      (show R.stage.π ≫ v ≫ u = (j ≫ i) ≫ s.π by
        rw [Category.assoc,hiπ,← Category.assoc j,hjπ,Category.assoc])⟩
  · rintro ⟨v',hv'⟩
    have hx : x ∈ Set.range i := by
      rw [hri]
      exact ⟨v v',hv'⟩
    obtain ⟨y,rfl⟩ := hx
    have hy : y ∈ Set.range j := by
      rw [hrj]
      refine ⟨v',u.isOpenEmbedding.injective ?_⟩
      change (v ≫ u) v' = (T.stage.π ≫ u) y
      rwa [← hiπ]
    obtain ⟨z,rfl⟩ := hy
    exact ⟨z,rfl⟩

theorem Shrink.overK {S T : Spread W} {s : Stage S.B}
    {u : T.B.S ⟶ S.B.S} {i : T.stage.X.S ⟶ s.X.S}
    (he : u ≫ S.j = T.j) (hiπ : i ≫ s.π = T.stage.π ≫ u) :
    i ≫ s.X.toSpec = T.stage.X.toSpec := by
  rw [← s.proj.2,← Category.assoc,hiπ,Category.assoc,← S.overK,← Category.assoc u,
    he,T.overK,T.stage.proj.2]

theorem Shrink.range {S T : Spread W} {u : T.B.S ⟶ S.B.S}
    (he : u ≫ S.j = T.j) :
    Set.range u = S.j ⁻¹' Set.range T.j := by
  rw [← he]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,rfl⟩
  · rintro ⟨y,hy⟩
    have := S.openImage
    exact ⟨y,S.j.isOpenEmbedding.injective hy⟩

namespace Discard

def Removed (T R : Spread W) : Prop :=
  ∃ (Z : Variety k) (g : Modification T.stage.X Z) (q : Z.S ⟶ T.B.S) (α : CurveClass T.stage.X),
    ProjectiveOver q ∧ g.f ≫ q = T.stage.π ∧ IsNormal Z.S ∧ Extremal g.f α ∧ SeesFloor T.stage.B α ∧ α T.stage.D < 0 ∧
    ∀ C : Curve T.stage.X, C.Vertical g.f →
      ¬∀ x, T.j (T.stage.π (C.f x)) ∈ Set.range R.j

def budget (S : Spread W) (H : Divisor S.stage.X) (n : ℕ) (T : Spread W) : ℕ :=
  (classes S.stage H n (S.j ⁻¹' Set.range T.j)).ncard

theorem budget_mono [IsAlgClosed k] {S T R : Spread W} {A H : Divisor S.stage.X}
    (h : Margin S.stage A H) (n : ℕ) (hx : Shrink (S := T) T.stage R) :
    budget S H n R ≤ budget S H n T := by
  obtain ⟨u,i,hu,he,_⟩ := hx
  have hs : S.j ⁻¹' Set.range R.j ⊆ S.j ⁻¹' Set.range T.j := by
    rintro _ ⟨x,hx⟩
    exact ⟨u x,by rw [← he] at hx;exact hx⟩
  exact Set.ncard_le_ncard (classes_mono _ _ _ hs) (finite_classes S.stage h.ample n _)

theorem less [IsAlgClosed k]
    {S T R : Spread W} {A H : Divisor S.stage.X} (h : Margin S.stage A H)
    {n : ℕ} (len : LengthOn T.stage.X) (hn : topologicalKrullDim T.stage.X.S = n)
    (hx : Shrink (S := S) S.stage T) (hy : Shrink (S := T) T.stage R)
    (hrem : Removed T R) : budget S H n R < budget S H n T := by
  obtain ⟨u,i,hu,he,hi,hiπ,hri,hk,hb,_⟩ := hx
  obtain ⟨v,j,hv,hf,_⟩ := hy
  obtain ⟨Z,g,q,α,hq,hg,hz,ha,hf',hneg,hrem'⟩ := hrem
  unfold budget
  rw [← Shrink.range he]
  have eq : Open.divisor i S.stage.B = T.stage.B := by
    ext P
    exact (((Open.proper _).mp hb).2 P).symm
  rw [← eq] at hf'
  refine h.decrease len n T.stage.π T.stage.proj hn T.stage.pair.1.2.1.1 T.stage.fac
    i (Shrink.overK he hiπ) u hiπ hri Z g q hq hg hz α ha hf' ?_ ?_ ?_
  · have he' : Open.divisor i S.stage.D = T.stage.D := by
      ext P
      simp only [Stage.D,Open.coeff,Finsupp.add_apply,((Open.proper _).mp hb).2,
        ((Open.proper _).mp hk).2]
    rwa [he']
  · rw [Shrink.range he]
    rintro _ ⟨x,hx⟩
    exact ⟨v x,by rw [← hf] at hx;exact hx⟩
  · intro C hC he'
    apply hrem' C hC
    intro x
    rw [← he]
    exact he' x


/-- Data on the current open model which survive arbitrary shrinkings
of the base through the distinguished point. -/
structure Model (f : W.S ⟶ U.S) (z : U.S) (p n : ℕ) where
  S : Spread W
  upper : ℝ
  range : InRange p S.stage.X
  dim : topologicalKrullDim S.stage.X.S = n
  keeps : f ⁻¹' {z} ⊆ Set.range S.j
  base : ∃ V : U.S.Opens, Set.range S.j = f ⁻¹' (V : Set U.S)
  normal : IsNormal S.B.S
  modif : ∃ b : Modification S.stage.X S.B, b.f = S.stage.π

variable {f : W.S ⟶ U.S} {z : U.S} {p n : ℕ}

abbrev Inc (x y : Model f z p n) :=
  Shrink (S := x.S) x.S.stage y.S ∧ y.upper ≤ x.upper

structure Act (x y : Model f z p n) where
  r : ℝ
  pos : 0 < r
  le : r ≤ x.upper
  next : y.upper ≤ r
  R : Stage x.S.B
  w : Wall x.S.stage R r
  neg : w.FloorNegative
  resize : Shrink (S := x.S) R y.S
  meet : ∃ a, f (x.S.j (x.S.stage.π a)) = z ∧ ¬ IsoAt w.f.f (w.f.f a)

def Successor (P : Model f z p n → Prop) (x : Model f z p n) : Prop :=
  ∃ a y, P a ∧ P y ∧ Inc x a ∧ Nonempty (Act a y)

variable [alg : IsAlgClosed k] [ch : CharP k p]

include alg ch in
theorem skip_inactive
    (len : ∀ {Y : Variety k}, topologicalKrullDim Y.S = n → InRange p Y → LengthOn Y)
    (P : Model f z p n → Prop) (x : Model f z p n)
    (hx : P x)
    (ha : ∃ A H, Margin x.S.stage A H)
    (step : ∀ a, P a → Successor P a ∨ ∃ d b, P b ∧ Inc a d ∧ Inc d b ∧ Removed d.S b.S) :
    Successor P x := by
  obtain ⟨A,H,h⟩ := ha
  have aux (m : ℕ) (a : Model f z p n) (ha : P a) (hi : Inc x a)
      (hb : budget x.S H n a.S = m) : Successor P x := by
    induction m using Nat.strong_induction_on generalizing a with
    | ind m ih =>
      rcases step a ha with ⟨t,y,ht,hy,hu,hact⟩|⟨d,b,hb',hj,hc,hrem⟩
      · exact ⟨t,y,ht,hy,⟨hi.1.trans hu.1,hu.2.trans hi.2⟩,hact⟩
      · have hlt := (less h (len d.dim d.range) d.dim (hi.1.trans hj.1) hc.1 hrem).trans_le
          (budget_mono h n hj.1)
        exact ih _ (hlt.trans_eq hb) b hb' ⟨hi.1.trans (hj.1.trans hc.1),hc.2.trans (hj.2.trans hi.2)⟩ rfl
  exact aux _ x hx ⟨Shrink.refl x.S,le_rfl⟩ rfl

/-- The initial data for applying directed termination over a fixed
marked fibre on any principal neighbourhood. -/
def Initial (x : Model f z p n) : Prop :=
  0 ≤ x.S.stage.C ∧
  (∃ δ : ℝ, 0 < δ ∧ δ • x.S.stage.C ≤ Fraction x.S.stage.B) ∧
  AmpleCartier x.S.stage.π x.S.stage.C ∧ AmpleFraction x.S.stage.π x.S.stage.B ∧
  ∀ P : Prime x.S.stage.X, f (x.S.j (x.S.stage.π P.val)) = z → x.S.stage.B P = 1

theorem Initial.restrict {x y : Model f z p n} (h : Initial x) (hi : Inc x y) :
    Initial y := by
  obtain ⟨u,i,hu,he,hi,hiπ,hri,_,hb,hc⟩ := hi.1
  obtain ⟨hpos,⟨δ,hδ,hres⟩,ha,⟨A,hA,hample,hfrac⟩,hfloor⟩ := h
  have hB := ((Open.proper i).mp hb).2
  have hC := ((Open.proper i).mp hc).2
  have hfr (P) : Fraction y.S.stage.B P = Fraction x.S.stage.B (Open.prime i P) := by
    simp only [Fraction,Finsupp.filter_apply,hB]
  refine ⟨fun P => by rw [Finsupp.zero_apply,hC];exact hpos _,⟨δ,hδ,fun P => ?_⟩,?_,
    ⟨Open.divisor i A,fun P => hA (Open.prime i P),Open.ample i u hiπ hri hample,
      fun P => ?_⟩,fun P hP => ?_⟩
  · rw [Finsupp.smul_apply,hC,hfr]
    exact hres _
  · have heq : y.S.stage.C = Open.divisor i x.S.stage.C := Finsupp.ext hC
    rw [heq]
    exact Open.ampleCartier i u hiπ hri ha
  · rw [hfr]
    exact hfrac _
  · rw [hB]
    apply hfloor
    change f ((i ≫ x.S.stage.π ≫ x.S.j) P.val) = z
    rwa [← Category.assoc,hiπ,Category.assoc,he]



/-- Infinite active choices give an actual sequence in the open-steps
formalism. The shrink after a wall also includes every discard made
on the outgoing model before its next active wall. -/
theorem sequence (P : Model f z p n → Prop) (x : Model f z p n) (hx : P x)
    (hi : Initial x) (hclosed : IsClosed ({z} : Set U.S))
    (H : Divisor W) (hH : Cartier H) (hpos : 0 ≤ H) (hs : support H = f ⁻¹' {z})
    (step : ∀ a, P a → Successor P a) :
    ∃ D : OpenSteps f, D.Marked z ∧ (∀ i, (D.w i).FloorNegative) ∧
      InRange p (D.S 0).stage.X ∧ topologicalKrullDim (D.S 0).stage.X.S = n ∧
      0 ≤ (D.S 0).stage.C ∧
      (∃ δ : ℝ, 0 < δ ∧ δ • (D.S 0).stage.C ≤ Fraction (D.S 0).stage.B) ∧
      AmpleCartier (D.S 0).stage.π (D.S 0).stage.C ∧
        AmpleFraction (D.S 0).stage.π (D.S 0).stage.B := by
  let I := {a : Model f z p n // P a}
  have obtain_choices (a : I) : ∃ b c : I, Inc a.val b.val ∧ Nonempty (Act b.val c.val) := by
    obtain ⟨b,c,hb,hc,h,h'⟩ := step a.val a.property
    exact ⟨⟨b,hb⟩,⟨c,hc⟩,h,h'⟩
  choose A F inc nw using obtain_choices
  let w (a : I) := Classical.choice (nw a)
  let t : ℕ → I := Nat.rec ⟨x,hx⟩ (fun _ a => F a)
  let m (i : ℕ) := (A (t i)).val
  let D : OpenSteps f :=
    { S := fun i => (m i).S
      r := fun i => (w (t i)).r
      pos := fun i => (w (t i)).pos
      mono := antitone_nat_of_succ_le fun i =>
        (w (t (i+1))).le.trans ((inc (t (i+1))).2.trans (w (t i)).next)
      openBase := fun i => (m i).base
      R := fun i => (w (t i)).R
      w := fun i => (w (t i)).w
      shrink := fun i => (w (t i)).resize.trans (inc (t (i+1))).1 }
  have hfirst : Initial (m 0) := hi.restrict (inc (t 0))
  refine ⟨D,?_,fun i => (w (t i)).neg,(m 0).range,(m 0).dim,hfirst.1,hfirst.2.1,
    hfirst.2.2.1,hfirst.2.2.2.1⟩
  exact D.marked_of_point_divisor z hclosed (fun i => (m i).keeps)
    (fun i => (w (t i)).meet) (fun i => (m i).normal) (fun i => (m i).modif)
    H hH hpos hs hfirst.2.2.2.2

def Terminates (f : W.S ⟶ U.S) (z : U.S) (p n : ℕ) : Prop :=
  ∀ D : OpenSteps f, D.Marked z → (∀ i, (D.w i).FloorNegative) →
    InRange p (D.S 0).stage.X → topologicalKrullDim (D.S 0).stage.X.S = n →
    0 ≤ (D.S 0).stage.C →
    (∃ δ : ℝ, 0 < δ ∧ δ • (D.S 0).stage.C ≤ Fraction (D.S 0).stage.B) →
    AmpleCartier (D.S 0).stage.π (D.S 0).stage.C →
    AmpleFraction (D.S 0).stage.π (D.S 0).stage.B → False

include alg ch in
theorem endpoint
    (len : ∀ {Y : Variety k}, topologicalKrullDim Y.S = n → InRange p Y → LengthOn Y)
    (P : Model f z p n → Prop)
    (x : Model f z p n) (hx : P x) (hi : Initial x)
    (hclosed : IsClosed ({z} : Set U.S))
    (H : Divisor W) (hH : Cartier H) (hpos : 0 ≤ H) (hs : support H = f ⁻¹' {z})
    (hmargin : ∀ a, P a → ∃ A H, Margin a.S.stage A H)
    (stop : Terminates f z p n)
    (step : ∀ a, P a → ¬Nef a.S.stage.π a.S.stage.D →
      Successor P a ∨ ∃ d b, P b ∧ Inc a d ∧ Inc d b ∧ Removed d.S b.S) :
    ∃ a, P a ∧ Nef a.S.stage.π a.S.stage.D := by
  by_contra! hn
  obtain ⟨D,hD,hw,hd,h₁,h₂,h₃,h₄,h₅⟩ :=
    sequence P x hx hi hclosed H hH hpos hs (fun a ha =>
      skip_inactive len P a ha (hmargin a ha) (fun y hy => step y hy (hn y hy)))
  exact stop D hD hw hd h₁ h₂ h₃ h₄ h₅

end Discard
end BCHM.Graphs
end
