module
public import BCHM.Session3.GenericGood
public import BCHM.Session3.GStepsActiveFibre
public import BCHM.Session3.GMainOpenWall
import BCHM.Session3.SpreadGeometry
import BCHM.Session4.ExPullback

/-! The first program centred at a point of the generic scheme. At a
nonclosed point the support of the exceptional divisor is the preimage
of its closure. The open restrictions need retain only the actual fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Discard
open Session3 Session4 Session1
variable {k : Type u} [Field k] {W U V : Variety k}
  {f : W.S ⟶ U.S} {z : U.S} {p n : ℕ} {s : Stage W}

variable [alg : IsAlgClosed k]

include alg in
theorem active_sequence [CharP k p] (P : Model f z p n → Prop) (x : Model f z p n) (hx : P x)
    (hi : Initial x)
    (step : ∀ a, P a → Successor P a) :
    ∃ D : OpenSteps f, ActiveFibre D z ∧ (∀ i, (D.w i).FloorNegative) ∧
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
  refine ⟨fun i => (m i).keeps,fun i => ?_⟩
  obtain ⟨y,hy,hchange⟩ := (w (t i)).meet
  obtain ⟨P,hP,hneg⟩ := (w (t i)).neg
  refine ⟨y,hy,hchange,P,hP,?_⟩
  exact Classical.byContradiction fun h => hchange (isoOutsideNegativePrime (w (t i)).w.cf
    (m i).S.stage.pair.1.2.1.1 P hneg y h)

include alg in
theorem active_endpoint [CharP k p]
    (len : ∀ {Y : Variety k}, topologicalKrullDim Y.S = n → InRange p Y → LengthOn Y)
    (P : Model f z p n → Prop)
    (x : Model f z p n) (hx : P x) (hi : Initial x)
    (hmargin : ∀ a, P a → ∃ A H, Margin a.S.stage A H)
    (stop : FibreTermination f z p n)
    (step : ∀ a, P a → ¬Nef a.S.stage.π a.S.stage.D →
      Successor P a ∨ ∃ d b, P b ∧ Inc a d ∧ Inc d b ∧ Removed d.S b.S) :
    ∃ a, P a ∧ Nef a.S.stage.π a.S.stage.D := by
  by_contra! hn
  obtain ⟨D,hD,hw,hd,h₁,h₂,h₃,h₄,h₅⟩ :=
    active_sequence P x hx hi (fun a ha =>
      skip_inactive len P a ha (hmargin a ha) (fun y hy => step y hy (hn y hy)))
  exact stop D hD hw hd h₁ h₂ h₃ h₄ h₅

include alg in
theorem histories_over [CharP k p] (hp : p.Prime)
    (len : ∀ {Y : Variety k}, topologicalKrullDim Y.S = n → InRange p Y → LengthOn Y)
    (a : Modification s.X W) (ha : a.f = s.π) (hz : z ∈ Set.range f)
    (hproper : ProjectiveOver f)
    (hw : IsNormal W.S) (hd : InRange p s.X) (hn : topologicalKrullDim s.X.S = n)
    (v : ℝ) (hv : 0 < v) (hu : Nef s.π (s.D+v • s.C))
    (hc : 0 ≤ s.C) (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B)
    (hC : AmpleCartier s.π s.C) (hA : AmpleFraction s.π s.B)
    (hfloor : ∀ P : Prime s.X, f (s.π P.val) = z → s.B P = 1)
    (stop : FibreTermination f z p n)
    (step : ∀ A : History f z p n s, ¬Nef A.T.stage.π A.T.stage.D →
      (∃ (B : History f z p n s) (t : Stage B.B) (r : ℝ) (w : Wall B.T.stage t r),
        Inc A.model B.model ∧ 0 < r ∧ r ≤ B.T.upper ∧ Nef t.π (t.D+r • t.C) ∧
        w.FloorNegative) ∨
      ∃ B : History f z p n s, Inc A.model B.model ∧ Removed A.model.S B.model.S) :
    ∃ A : History f z p n s, Nef A.T.stage.π A.T.stage.D := by
  obtain ⟨x,hx,hi⟩ := History.first f z s a ha hw hd hn v hv hu hc hδ hC hA hfloor
  have hmargin (y : Model f z p n) (hy : Reached s y) : ∃ D J, Margin y.S.stage D J := by
    obtain ⟨A,rfl⟩ := hy
    exact restore hp A.start A.T (A.ample hA)
  suffices h : ∃ y : Model f z p n, Reached s y ∧ Nef y.S.stage.π y.S.stage.D by
    obtain ⟨_,⟨A,rfl⟩,he⟩ := h
    exact ⟨A,he⟩
  refine active_endpoint len _ x hx hi hmargin stop ?_
  rintro _ ⟨A,rfl⟩ hn
  rcases step A hn with ⟨B,t,r,w,hB,hp,hle,hnef,hw⟩|⟨B,hB,hrem⟩
  · by_cases hm : Active B.model w.f.f
    · obtain ⟨C,hC⟩ := B.advance w hp hle hnef hw hm
      exact Or.inl ⟨B.model,C.model,B.reached,C.reached,hB,hC⟩
    obtain ⟨y,hy,hxy,hd⟩ := remove_inactive hproper (Reached s) (shrink_histories s hz)
      B.model B.reached w.f w.q w.proj w.left w.cf.2.1 w.rank w.neg hw hm
    exact Or.inr ⟨B.model,y,hy,hB,hxy,hd⟩
  · exact Or.inr ⟨A.model,B.model,B.reached,⟨Shrink.refl _,le_rfl⟩,hB,hrem⟩

/- For the unmarked program a failure must be retained over the specified
point. If none occurs there, all other failures can be discarded using
properness. No finiteness assumption on the failure locus is needed here. -/
include alg in
theorem unmarked_over [CharP k p] (hp : p.Prime) (input : GraphWallInput k p n)
    (hf : ProjectiveOver f) (hz : z ∈ Set.range f)
    (hb : RationalDiv s.B) (hc : RationalDiv s.C)
    {E : Divisor s.X} (he : FloorForm s.π s.B s.D E)
    (a : Modification s.X W) (ha : a.f = s.π)
    (hw : IsNormal W.S) (hd : InRange p s.X) (hn : topologicalKrullDim s.X.S = n)
    (v : ℝ) (hv : 0 < v) (hu : Nef s.π (s.D+v • s.C))
    (hc' : 0 ≤ s.C) (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B)
    (hC : AmpleCartier s.π s.C) (hA : AmpleFraction s.π s.B)
    (hfloor : ∀ P : Prime s.X, f (s.π P.val) = z → s.B P = 1)
    (stop : FibreTermination f z p n) :
    (∃ A : History f z p n s, Nef A.T.stage.π A.T.stage.D) ∨
      ∃ (A : History f z p n s) (F : GraphFailure A.T.stage) (y : F.T.S),
        f (A.j (F.q y)) = z ∧ FailsAt F.f A.T.stage.K A.T.stage.B y := by
  apply or_iff_not_imp_right.mpr
  intro h
  apply histories_over hp (fun {_} hdim hr => input.length hdim hr)
    a ha hz hf hw hd hn v hv hu hc' hδ hC hA hfloor stop
  apply History.next_given_good hp input hz hb hc he
  intro A F _
  let bad := {y : F.T.S | FailsAt F.f A.T.stage.K A.T.stage.B y}
  have : IsProper F.q := isProper_of_isProjectiveMorphism _ F.proj.1
  have hoff : ∀ b ∈ F.q '' bad, f (A.j b) ≠ z := by
    rintro _ ⟨y,hy,rfl⟩ hyz
    exact h ⟨A,F,y,hyz,hy⟩
  obtain ⟨O,hO,hgood⟩ := away_base A.model hf _
    (F.q.isClosedMap _ (failureClosed F.f _ _)) hoff
  exact ⟨O,hO,fun y hy hy' => hgood _ ⟨y,hy',rfl⟩ hy⟩

include alg in
theorem marked_over {b : ℕ} [CharP k p] (hp : p.Prime)
    (input : GraphWallInput k p n) (hzero : ZeroFloorInput k p n)
    (g : U.S ⟶ V.S) (hg : g ≫ V.toSpec = U.toSpec) (hzg : g z = genericPoint V.S)
    (hv' : Regular V) (hdim : topologicalKrullDim V.S = b)
    (hi : LargerBases k n b) (hf : ProjectiveOver f) (hz : z ∈ Set.range f)
    (hb : RationalDiv s.B) (hc : RationalDiv s.C)
    {E : Divisor s.X} (he : FloorForm s.π s.B s.D E)
    (a : Modification s.X W) (ha : a.f = s.π)
    (hw : IsNormal W.S) (hd : InRange p s.X) (hn : topologicalKrullDim s.X.S = n)
    (v : ℝ) (hv : 0 < v) (hu : Nef s.π (s.D+v • s.C))
    (hc' : 0 ≤ s.C) (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B)
    (hC : AmpleCartier s.π s.C) (hA : AmpleFraction s.π s.B)
    (hfloor : ∀ P : Prime s.X, f (s.π P.val) ∈ closure {z} → s.B P = 1)
    (H : Divisor W) (hH : Cartier H) (hpos : 0 ≤ H) (hs : support H = f ⁻¹' closure {z})
    (stop : FibreTermination f z p n) :
    ∃ A : History f z p n s, Nef A.T.stage.π A.T.stage.D :=
  histories_over hp (fun {_} hdim hr => input.length hdim hr)
    a ha hz hf hw hd hn v hv hu hc' hδ hC hA
    (fun P h => hfloor P (subset_closure (Set.mem_singleton_iff.mpr h))) stop
    (History.next_given_good hp input hz hb hc he
      (fun A => A.good_over hp hzero g hg hzg hv' hdim hi hf hfloor H hH hpos hs))

end BCHM.Graphs.Discard
end
