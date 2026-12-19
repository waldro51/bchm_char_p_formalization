module

public import BCHM.Session1.CriticalContraction
public import BCHM.Session1.CriticalTermination
public import BCHM.Session1.CriticalZero
public import BCHM.Session1.CriticalInversion
public import BCHM.Session1.CriticalCompare
public import BCHM.Graphs

import all BCHM.Session3.GMainEndpoint
import BCHM.Session3.GMainTransforms
import BCHM.Session3.GMainDirection
import BCHM.Session4.ExComposeComparison
import BCHM.Session3.GMainWall
import BCHM.Session4.ExFloorWall
import BCHM.Session3.GStepsSigns
import BCHM.Session3.ValPencilTorus
import BCHM.Session3.PencilInduction
import BCHM.Session3.GraphClean

/-! The only calls of the dimension induction in these wall arguments
are on strata of positive codimension. The natural number p + 1
in the graph records is the strict dimension bound, not a field
characteristic. The two signs of the second floor are treated by
the comparison and pencil constructions. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open scoped Classical Topology
universe u v
namespace BCHM.Graphs
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p] {W : Variety k}
theorem no_fractional_successors_through_char {S : Type v}
    (stage : S → Stage W) (upper : S → ℝ) (s₀ : S)
    (stop : FractionalStop k (p+1) (topologicalKrullDim (stage s₀).X.S))
    (hr : InRange (p+1) (stage s₀).X)
    (hc : 0 ≤ (stage s₀).C ∧ ∃ δ : ℝ, 0 < δ ∧ δ • (stage s₀).C ≤ Fraction (stage s₀).B)
    (hC : AmpleCartier (stage s₀).π (stage s₀).C)
    (ha : AmpleFraction (stage s₀).π (stage s₀).B) :
    ¬ (∀ s, ∃ t, 0 < upper t ∧ upper t ≤ upper s ∧
      ∃ w : Wall (stage s) (stage t) (upper t), w.FloorNegative) := by
  intro next
  choose F hpos hle wall hwall using next
  let seq : ℕ → S := Nat.rec s₀ (fun _ s => F s)
  let r : Run W :=
    { s := stage ∘ seq
      u := fun i => upper (seq (i+1))
      pos := fun i => hpos (seq i)
      mono := antitone_nat_of_succ_le fun i => hle (seq (i+1))
      w := fun i => wall (seq i) }
  exact stop r rfl hr hc hC ha fun i => hwall (seq i)

end BCHM.Graphs
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Graphs
open Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {p : ℕ} [CharP k p]
theorem endpoint_of_exceptional_steps_through_char (hp : p.Prime)
    (stop : FractionalStop k (p+1) (topologicalKrullDim X.S))
    (hd : InRange (p+1) X) (a : Modification X W) (hf : QFactorial X) (K B : Divisor X)
    (hb : Dlt K B) (hr : RationalDiv B) {r : ℕ} (E : Fin r → Prime X)
    (hE : Enumerates a E) (he : ∀ i, B (E i) = 1) (hs : Spanning a E)
    (ha : AmpleFraction a.f B)
    (hstep : ∀ s : Stage W, InRange (p+1) s.X → ExceptionalData s →
      RationalDiv s.B → RationalDiv s.C → ∀ v : ℝ, 0 < v → Nef s.π (s.D+v • s.C) →
      ¬ Nef s.π s.D → ExceptionalStep s v) :
    ∃ (φ : BirationalContraction a.f) (L G : Divisor φ.Y), QFactorial φ.Y ∧
      TransformsTo φ K L ∧ TransformsTo φ B G ∧ Dlt L G ∧
      Negative φ (K+B) (L+G) ∧ Nef φ.ρ (L+G) := by
  have hx := hb.1.2.1.1
  obtain ⟨C,v,hC,hc,hδ,hv,hupper⟩ :=
    fractional_scaling_start a hx K B hb.1.2.1.2.2 hr ha
  have hc' : RationalDiv C := Session5.ratOfQC ⟨1,one_pos,by simpa using hC.1⟩
  let start : Stage W := ⟨X,a.f,a.projective,hf,K,B,C,hb⟩
  have hstart : ExceptionalData start := ⟨a,rfl,r,E,hE,hs,he⟩
  let id := Modification.identity X
  let φ : BirationalContraction a.f :=
    ⟨X,hx,a.f,a.projective,X,hx,id,id,rfl,fun _ h => h⟩
  have ht (D : Divisor X) : TransformsTo φ D D := fun _ _ _ hp hq =>
    congrArg D (Subtype.ext (hq.symm.trans hp))
  have hD := hb.1.2.1.2.2
  obtain ⟨A,hA,_,_⟩ := pullbackExists hx hx id (K+B) hD
  have hneg : Negative φ (K+B) (K+B) :=
    ⟨⟨hD,fun J => ⟨A J,A J,hA J,hA J,le_rfl,fun _ => rfl⟩⟩,
      fun _ h h' => (h' h).elim⟩
  let initial : ExceptionalState start :=
    ⟨φ,hf,K,B,C,hb,ht _,ht _,ht _,hneg,v,hv,hupper⟩
  by_contra hnone
  apply no_fractional_successors_through_char ExceptionalState.stage ExceptionalState.upper
    initial stop hd ⟨hc,hδ⟩ hC ha
  intro S
  have hdim : topologicalKrullDim S.φ.Y.S = topologicalKrullDim X.S :=
    (dimensionOfModification S.φ.b).symm.trans (dimensionOfModification S.φ.a)
  have hd' : InRange (p+1) S.stage.X := ⟨hd.1,hdim.trans_lt hd.2⟩
  obtain ⟨hm,hB,hC⟩ := marked_state S hstart hr hc'
  apply next_state S
  apply hstep S.stage hd' hm hB hC S.upper S.positive S.nef
  exact fun hn => hnone ⟨S.φ,S.K,S.B,S.fac,S.canonical,S.boundary,S.pair,S.comparison,hn⟩

end BCHM.Graphs
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {p : ℕ} [CharP k p]
theorem graph_failure_wall_through_char (hp : p.Prime) (input : GraphWallInput k (p+1) (topologicalKrullDim W.S))
    (s : Stage W) (hd : InRange (p+1) s.X) (b : Modification s.X W) (he : b.f = s.π)
    (hB : RationalDiv s.B) (hC : RationalDiv s.C)
    {E : Divisor s.X} (hF : FloorForm s.π s.B s.D E)
    (v : ℝ) (hv : 0 < v) (hu : Nef s.π (s.D+v • s.C))
    (hstop : ¬ ExceptionalStep s v) (hn : ¬ Nef s.π s.D) :
    ∃ F : GraphFailure s, ∃ u : ℝ, 0 < u ∧ u ≤ v ∧ Nef s.π (s.D+u • s.C) ∧
      F.ray s.D < 0 ∧ F.ray (s.D+u • s.C) = 0 := by
  obtain ⟨X,π,hπ,hf,K,B,C,hpair⟩ := s
  change Modification X W at b
  change b.f = π at he
  subst π
  let s : Stage W := ⟨X,b.f,hπ,hf,K,B,C,hpair⟩
  have hx := hpair.1.2.1.1
  have hD := ratAdd (ratOfCanonical hpair.1.2.1.2.1) hB
  obtain ⟨n,hn',_⟩ := hpair.1.2.1.2.1
  have short (α) (hα : Extremal b.f α) (hneg : α (K+B) < 0) (hj : SeesFloor B α) :
      ∃ Z : Curve X, OnRay α Z.cls ∧ 0 < -degree Z (K+B) ∧
        -degree Z (K+B) ≤ 2*((n:ℝ)-1) := by
    obtain ⟨Z,_,_,hz,hneg,hbd⟩ := input.length (dimensionOfModification b) hd n hn' hf b.f hπ K B hpair α hα hj hneg
    exact ⟨Z,hz,hneg,hbd⟩
  obtain ⟨u,α,hp',hle,hwall,hα,hneg,hj,heq⟩ :=
    FloorForm.threshold b hx hf hF C (qcOfRat hf hD) (qcOfRat hf hC) v hv hu hn _ short
  obtain ⟨Z,hz,hdeg,_⟩ := short α hα hneg hj
  obtain ⟨T,f,q,he,hq,hc,hr,hcurves,hdesc,hfac⟩ :=
    input.contract (dimensionOfModification b) hd hf b.f hπ K B hpair α hα hj hneg
  have hray (Y : Curve X) (hy : Y.Vertical f.f) : OnRay α Y.cls := by
    have hy' : Y.Vertical b.f := by
      rw [← he]
      exact fun x y => congrArg q (hy x y)
    exact (hcurves Y hy').mp hy
  have neg (A : Divisor X) (ha : α A < 0) : Ample f.f (-A) := by
    apply ample_on_ray f hx hf hray
    simpa using (show 0 < α ((-1 : ℝ) • A) by
      rw [coneSmul hx (realCartierOfFactorial hf _) _ hα.1,neg_one_mul]
      exact neg_pos.mpr ha)
  have hnD := neg (K+B) hneg
  obtain ⟨S,hS,hS'⟩ := hj
  have hs := neg _ hS'
  have hnflip : ¬ (Small f → FlipExists f K B) := by
    intro hflip
    obtain ⟨R,hR,hpull⟩ := descended_wall_class f hx hc.2.1
      (hdesc _ (rational_wall_class hx hf hD hC α heq Z hz hdeg) heq)
    obtain ⟨t,w,hw,hnext⟩ := completeFloorWall (s := s) (u := u) hwall
      f hc hr q hq he hnD hflip hfac R hR hpull S hS hs
    exact hstop ⟨u,mapOfWall w,t.K,t.B,t.C,t.fac,t.pair,hp',hle,
      transformsWallCanonical w,w.boundary,w.scaling,negativeAtWall w hp',
      hnext,w,hw⟩
  push Not at hnflip
  obtain ⟨hsmall,hnf⟩ := hnflip
  refine ⟨⟨T,f,q,he,hq,hsmall,hc,hr,α,hα,hray,hdesc,hnD,⟨S,hS,hS'⟩,
    fun P hP => le_of_not_gt fun h => ?_,hnf,⟨u,hp',hneg,heq⟩⟩,u,hp',hle,hwall,hneg,heq⟩
  exact hnf (input.opposite (dimensionOfModification b) hd f hf hsmall hc hr K B hpair hnD hB S P hS hs hP
    (ample_on_ray f hx hf hray h))

theorem graph_failure_through_char (hp : p.Prime) (input : GraphWallInput k (p+1) (topologicalKrullDim W.S))
    (s : Stage W) (hd : InRange (p+1) s.X) (b : Modification s.X W) (he : b.f = s.π)
    (hB : RationalDiv s.B) (hC : RationalDiv s.C)
    {E : Divisor s.X} (hF : FloorForm s.π s.B s.D E)
    (v : ℝ) (hv : 0 < v) (hu : Nef s.π (s.D+v • s.C))
    (hstop : ¬ ExceptionalStep s v) (hn : ¬ Nef s.π s.D) :
    Nonempty (GraphFailure s) := by
  obtain ⟨F,_⟩ := graph_failure_wall_through_char hp input s hd b he hB hC hF v hv hu hstop hn
  exact ⟨F⟩

end BCHM.Graphs
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs
open Session4
variable {k : Type u} [Field k] {X W : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]
include alg ch

private theorem exceptional_endpoint_through_char (hp : p.Prime) (h5 : 5 < p) (hd : InRange (p+1) X)
    {m : ℕ} (hX : topologicalKrullDim X.S = m) (ih : Through.{u} p (m-1))
    (a : Modification X W) (hw : IsNormal W.S) (hx : Regular X) (K B : Divisor X)
    (hb : Dlt K B) (hr : RationalDiv B) {r : ℕ} (E : Fin r → Prime X)
    (hE : Enumerates a E) (he : ∀ i, B (E i) = 1) (hs : Spanning a E)
    (ha : AmpleFraction a.f B) :
    ∃ (φ : BirationalContraction a.f) (L G : Divisor φ.Y), QFactorial φ.Y ∧
      TransformsTo φ K L ∧ TransformsTo φ B G ∧ Dlt L G ∧
      Negative φ (K+B) (L+G) ∧ Nef φ.ρ (L+G) := by
  have hf : QFactorial X := fun D hD => ⟨1,one_pos,by simpa using hx.integralCartier D hD⟩
  apply endpoint_of_exceptional_steps_through_char hp
    (fun {_} r e hr => no_fractional_through_char hp ih r (ThroughChar.ofCap h5 hr) (e.trans hX)) hd a hf K B hb hr E hE he hs ha
  rintro ⟨Y,π,hπ,hY,L,G,H,hpair⟩ hdy hdata hrat hH v hv hnef hn
  change ∃ b : Modification Y W, b.f = π ∧ ∃ (m : ℕ) (F : Fin m → Prime Y),
    Enumerates b F ∧ Spanning b F ∧ ∀ i, G (F i) = 1 at hdata
  obtain ⟨b,hb',m,F,hF,hspan,hfloor⟩ := hdata
  subst π
  have len : LengthOn Y := criticalLengthOn hp (ThroughChar.ofCap h5 hdy)
  have gen : GenerationOn Y := criticalGenerationOn hp (ThroughChar.ofCap h5 hdy)
  let s : Stage W := ⟨Y,b.f,hπ,hY,L,G,H,hpair⟩
  have hy := hpair.1.2.1.1
  have hD := Session5.ratAdd (Session5.ratOfCanonical hpair.1.2.1.2.1) hrat
  obtain ⟨n,hn',_⟩ := hpair.1.2.1.2.1
  have short (α) (hα : Extremal b.f α) (ha : α (L+G) < 0)
      (hj : ∃ i, α (F i).divisor < 0) :
      ∃ Z : Curve Y, OnRay α Z.cls ∧ 0 < -degree Z (L+G) ∧
        -degree Z (L+G) ≤ 2*((n:ℝ)-1) := by
    obtain ⟨j,hj⟩ := hj
    obtain ⟨Z,_,_,hz,hneg,hbd⟩ := len n hn' hY b.f hπ L G hpair α hα
      ⟨F j,hfloor j,hj⟩ ha
    exact ⟨Z,hz,hneg,hbd⟩
  obtain ⟨u,α,hu,huv,hwall,hα,hneg,hj,heq⟩ := rational_exceptional_threshold b hy hY (L+G) H
    (Session5.qcOfRat hY hD) (Session5.qcOfRat hY hH) v hv hnef hn F _
    (exceptional_ray b hy hw hY F hF hspan) short
  obtain ⟨Z,hz,hdeg,_⟩ := short α hα hneg hj
  obtain ⟨j,hj⟩ := hj
  have hflo : SeesFloor G α := ⟨F j,hfloor j,hj⟩
  obtain ⟨A,_,hA,_,_,hsupp⟩ := supportingDivisorCritical hp (ThroughChar.ofCap h5 hdy) hY b.f hπ L G hpair α hα hflo hneg
  obtain ⟨T,f,q,he,hq,hc,hR,hcurves,hdesc,hfac⟩ :=
    contractFloorOf len gen hY b.f hπ L G hpair α hα hflo hneg
  obtain ⟨hDneg,⟨i,hi⟩,hpos⟩ := exceptional_signs b hy hw hY F hF hspan
    (L+G) α hα hneg j hj A hA hsupp f q he hc.2.1 hcurves
  have hflip : Small f → FlipExists f L G := by
    intro hsmall
    obtain ⟨l,hl⟩ := hpos hsmall
    exact Session3.Zero.opposite_dimension_through_char hp hdy f hY hsmall hc hR L G hpair hDneg hrat (F i) (F l)
      (hfloor i) hi (hfloor l) hl
      (rankOneDescentOf len gen hY f hc hR L G hpair hDneg (F i) (hfloor i) hi)
      (fun _ _ _ hr hd D hrank pos => Comparison.oppositeOrZeroCritical hp
        (ThroughChar.ofCap h5 hr) hd D hrank pos.le (fun hz => (pos.ne' hz).elim))
  obtain ⟨R,hR',hpull⟩ := descended_wall_class f hy hc.2.1
    (hdesc _ (rational_wall_class hy hY hD hH α heq Z hz hdeg) heq)
  obtain ⟨t,w,hneg',hnext⟩ := Session4.completeFloorWall (s := s) (u := u) hwall
    f hc hR q hq he hDneg hflip hfac R hR' hpull (F i) (hfloor i) hi
  exact ⟨u,Session4.mapOfWall w,t.K,t.B,t.C,t.fac,t.pair,hu,huv,
    Session4.transformsWallCanonical w,w.boundary,w.scaling,Session4.negativeAtWall w hu,
    hnext,w,hneg'⟩


theorem lcNear_through_char (hp : p.Prime) (h5 : 5 < p) {n : ℕ}
    (ih : Through.{u} p (n-1)) : LcNearInput k (p+1) n := by
  intro X e hd hX S K B h he hr hs N L Θ ha hk
  refine Inversion.lcNear_of_exceptional_through_char hp (ThroughChar.ofCap h5 hd)
    hX h he hr hs ha hk ?_ saturatedSupport
  intro Y a hn hy hf K' G hdlt hrat r E hE he' ha'
  have hdy : InRange (p+1) Y := ⟨hd.1,by rw [dimensionOfModification a]; exact hd.2⟩
  have hspan := (exceptionalBasis a hdlt.1.2.1.1 hn hf hX E hE).1
  obtain ⟨φ,L',G',hfac,hL,hG,hdlt',_,hne⟩ :=
    exceptional_endpoint_through_char hp h5 hdy ((dimensionOfModification a).trans e)
      ih a hn hy K' G hdlt hrat E hE he' hspan ha'
  exact ⟨φ,L',G',hfac,hL,hG,hdlt',hne⟩

theorem wall_through_char (hp : p.Prime) (h5 : 5 < p) {n : ℕ}
    (ih : Through.{u} p (n-1)) : GraphWallInput k (p+1) n := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro U r e hr
    exact no_fractional_through_char hp ih r (ThroughChar.ofCap h5 hr) e
  · intro U r e hr
    exact no_restart_through_char hp ih r (ThroughChar.ofCap h5 hr) e
  · intro X _ hd
    exact criticalLengthOn hp (ThroughChar.ofCap h5 hd)
  · intro X U _ hd
    exact contractFloorCritical hp (ThroughChar.ofCap h5 hd)
  · intro X W _ hd a hf ha hc hr K B h hn hq S P hs hS hb hP
    exact Session3.Zero.opposite_dimension_through_char hp hd a hf ha hc hr K B h hn hq
      S P hs hS hb hP
      (rankOneDescentCritical hp (ThroughChar.ofCap h5 hd) hf a hc hr K B h hn S hs hS)
      (fun _ _ _ hr hd D hrank pos => Comparison.oppositeOrZeroCritical hp
        (ThroughChar.ofCap h5 hr) hd D hrank pos.le (fun hz => (pos.ne' hz).elim))

theorem reduction_input_through_char (hp : p.Prime) (h5 : 5 < p) {n : ℕ} :
    Reduction.Input k (p+1) n := by
  refine ⟨?_,?_,fun {_ _ _ _ _} g hg {_} hs ha {_} hG y ht hx =>
    g.sncAt_torus hg hs ha hG y ht hx⟩
  · intro X W a K B _ d S hs hS
    exact rankOneDescentCritical hp (ThroughChar.ofCap h5 d.range) d.fac a d.contraction
      d.rank K B d.dlt d.neg S hs hS
  · intro X W D _ hd hn rank neg C hf
    exact (Comparison.pencilFailureCritical hp (ThroughChar.ofCap h5 hd) hn rank neg C hf).2

theorem zero_input_through_char (hp : p.Prime) (h5 : 5 < p) {n : ℕ} :
    ZeroFloorInput k (p+1) n := by
  intro X W _ hd hn D hr he hoff
  exact Comparison.oppositeOrZeroCritical hp (ThroughChar.ofCap h5 hd)
    hn D hr he.ge (fun _ => hoff)

end BCHM.Graphs
end
