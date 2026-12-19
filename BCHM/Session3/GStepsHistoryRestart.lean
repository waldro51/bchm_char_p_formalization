module

public import BCHM.Session3.GenericEndpoint
public import BCHM.Session3.GStepsHistoryMargin
public import BCHM.Session3.GStepsRestartAt
import BCHM.Session3.SpreadGeometry
import BCHM.Session3.GStepsContract
import BCHM.Session4.ExPullback

/-!
# Termination of histories with a restart

Successive open restrictions may discard changes away from the retained
fibre. They preserve the initial comparison by restriction of single-prime
representatives at every parameter up to the restart value.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs.Discard
open Session3 Session4 Session1
variable {k : Type u} [Field k] {W U : Variety k}
  {f : W.S ⟶ U.S} {z : U.S} {p n : ℕ} {s : Stage W}

variable [alg : IsAlgClosed k]

private theorem first_restart (f : W.S ⟶ U.S) (z : U.S) (s : Stage W)
    (a : Modification s.X W) (ha : a.f = s.π)
    (hw : IsNormal W.S) (hd : InRange p s.X) (hn : topologicalKrullDim s.X.S = n)
    (v : ℝ) (hv : 0 < v) (hu : Nef s.π (s.D+v • s.C))
    : ∃ x : Model f z p n, Reached s x ∧ Shrink (S := whole s) s x.S ∧ x.upper ≤ v := by
  have hx := s.pair.1.2.1.1
  let id := Modification.identity s.X
  let φ : BirationalContraction s.π :=
    ⟨s.X,hx,s.π,s.proj,s.X,hx,id,id,rfl,fun _ h => h⟩
  have ht (D : Divisor s.X) : TransformsTo φ D D := fun _ _ _ hp hq =>
    congrArg D (Subtype.ext (hq.symm.trans hp))
  have hd' := s.pair.1.2.1.2.2
  obtain ⟨A,hA',_,_⟩ := pullbackExists hx hx id s.D hd'
  have hn' : Negative φ s.D s.D :=
    ⟨⟨hd',fun J => ⟨A J,A J,hA' J,hA' J,le_rfl,fun _ => rfl⟩⟩,
      fun _ h h' => (h' h).elim⟩
  let init : ExceptionalState s :=
    ⟨φ,s.fac,s.K,s.B,s.C,s.pair,ht _,ht _,ht _,hn',v,hv,hu⟩
  let H : History f z p n s :=
    ⟨W,𝟙 _,inferInstance,Category.id_comp _,s,a,ha,Shrink.refl (whole s),init,hd,hn,
      fun x _ => ⟨x,rfl⟩,⟨⊤,by ext x;exact ⟨fun _ => trivial,fun _ => ⟨x,rfl⟩⟩⟩,hw⟩
  exact ⟨H.model,H.reached,Shrink.refl _,le_rfl⟩

include alg in
private theorem restarted_sequence [CharP k p] (P : Model f z p n → Prop) (x : Model f z p n) (hx : P x)
    {v : ℝ} (hi : Shrink (S := whole s) s x.S) (hu : x.upper ≤ v)
    (step : ∀ a, P a → Successor P a) :
    ∃ D : OpenSteps f, ActiveFibre D z ∧ (∀ i, (D.w i).FloorNegative) ∧
      InRange p (D.S 0).stage.X ∧ topologicalKrullDim (D.S 0).stage.X.S = n ∧
      Shrink (S := whole s) s (D.S 0) ∧ D.r 0 ≤ v := by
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
  refine ⟨D,?_,fun i => (w (t i)).neg,(m 0).range,(m 0).dim,hi.trans (inc (t 0)).1,
    (w (t 0)).le.trans ((inc (t 0)).2.trans hu)⟩
  refine ⟨fun i => (m i).keeps,fun i => ?_⟩
  obtain ⟨y,hy,hchange⟩ := (w (t i)).meet
  obtain ⟨P,hP,hneg⟩ := (w (t i)).neg
  refine ⟨y,hy,hchange,P,hP,?_⟩
  exact Classical.byContradiction fun h => hchange (isoOutsideNegativePrime (w (t i)).w.cf
    (m i).S.stage.pair.1.2.1.1 P hneg y h)

include alg in
private theorem no_restart [CharP k p] (hp : p.Prime) (ih : Through.{u} p (n-1))
    (D : OpenSteps f) (hD : ActiveFibre D z)
    (hd : InRange p (D.S 0).stage.X) (hn : topologicalKrullDim (D.S 0).stage.X.S = n)
    (h : Shrink (S := whole s) s (D.S 0))
    (hc : 0 ≤ s.C) (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B)
    {v : ℝ} (hr : Restart s v) (hv : D.r 0 ≤ v) : False := by
  obtain ⟨u,i,hu,he,hi,hiπ,hri,hk,hb,hc'⟩ := h
  obtain ⟨δ,hδ,hctl⟩ := hδ
  have hB := ((Open.proper i).mp hb).2
  have hC := ((Open.proper i).mp hc').2
  have hfr (P) : Fraction (D.S 0).stage.B P = Fraction s.B (Open.prime i P) := by
    simp only [Fraction,Finsupp.filter_apply,hB]
  have hpos : 0 ≤ (D.S 0).stage.C := fun P => by
    rw [Finsupp.zero_apply,hC];exact hc _
  have hbound : δ • (D.S 0).stage.C ≤ Fraction (D.S 0).stage.B := by
    intro P
    rw [Finsupp.smul_apply,hC,hfr]
    exact hctl _
  have hover := Shrink.overK (S := whole s) (T := D.S 0) (s := s) he hiπ
  have hs : ∀ᶠ l in atTop, ¬D.activeAt z l := by
    refine D.avoids_at_reserve hp ih z hD.1 hd hn hpos ⟨δ,hδ,hbound⟩ v hv ?_
    intro P hP x hx hle
    obtain ⟨F⟩ := Cuts.by_restart hp hc hδ hctl hr ((hB P).symm.trans hP) hx hle
    exact Cuts.Reserve.restrict i u hiπ hri hover hk hb hc' hP F
  obtain ⟨l,hl⟩ := hs.exists
  exact hl (hD.2 l)

include alg in
theorem histories_restart [CharP k p] (hp : p.Prime)
    (a : Modification s.X W) (ha : a.f = s.π) (hz : z ∈ Set.range f)
    (hproper : ProjectiveOver f)
    (hw : IsNormal W.S) (hd : InRange p s.X) (hn : topologicalKrullDim s.X.S = n)
    (v : ℝ) (hv : 0 < v) (hu : Nef s.π (s.D+v • s.C))
    (hc : 0 ≤ s.C) (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B)
    (hr : Restart s v) (ih : Through.{u} p (n-1))
    (step : ∀ A : History f z p n s, ¬Nef A.T.stage.π A.T.stage.D →
      (∃ (B : History f z p n s) (t : Stage B.B) (r : ℝ) (w : Wall B.T.stage t r),
        Inc A.model B.model ∧ 0 < r ∧ r ≤ B.T.upper ∧ Nef t.π (t.D+r • t.C) ∧
        w.FloorNegative) ∨
      ∃ B : History f z p n s, Inc A.model B.model ∧ Removed A.model.S B.model.S) :
    ∃ A : History f z p n s, Nef A.T.stage.π A.T.stage.D := by
  obtain ⟨x,hx,hi,hv₀⟩ := first_restart f z s a ha hw hd hn v hv hu
  have hmargin (y : Model f z p n) (hy : Reached s y) : ∃ D J, Margin y.S.stage D J := by
    obtain ⟨A,rfl⟩ := hy
    exact A.margin_of_restart hp hc hv hr
  suffices h : ∃ y : Model f z p n, Reached s y ∧ Nef y.S.stage.π y.S.stage.D by
    obtain ⟨_,⟨A,rfl⟩,he⟩ := h
    exact ⟨A,he⟩
  by_contra! hnef
  suffices step' : ∀ y : Model f z p n, Reached s y → Successor (Reached s) y ∨
      ∃ d b, Reached s b ∧ Inc y d ∧ Inc d b ∧ Removed d.S b.S by
    obtain ⟨D,hD,_,h₁,h₂,h₃,h₄⟩ := restarted_sequence (Reached s) x hx hi hv₀
      (fun y hy => skip_inactive (fun {_} hdim hr => lengthOn_of_through hp hr hdim ih)
        (Reached s) y hy (hmargin y hy) step')
    exact no_restart hp ih D hD h₁ h₂ h₃ hc hδ hr h₄
  rintro _ ⟨A,rfl⟩
  have hn := hnef A.model A.reached
  rcases step A hn with ⟨B,t,r,w,hB,hp,hle,hnef,hw⟩|⟨B,hB,hrem⟩
  · by_cases hm : Active B.model w.f.f
    · obtain ⟨C,hC⟩ := B.advance w hp hle hnef hw hm
      exact Or.inl ⟨B.model,C.model,B.reached,C.reached,hB,hC⟩
    obtain ⟨y,hy,hxy,hd⟩ := remove_inactive hproper (Reached s) (shrink_histories s hz)
      B.model B.reached w.f w.q w.proj w.left w.cf.2.1 w.rank w.neg hw hm
    exact Or.inr ⟨B.model,y,hy,hB,hxy,hd⟩
  · exact Or.inr ⟨A.model,B.model,B.reached,⟨Shrink.refl _,le_rfl⟩,hB,hrem⟩

end BCHM.Graphs.Discard
end
