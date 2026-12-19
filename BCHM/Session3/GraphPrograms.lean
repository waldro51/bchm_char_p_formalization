module

public import BCHM.Session3.GraphTrace
public import BCHM.Session3.GraphContract
public import BCHM.Session3.GraphRestart
import BCHM.Session3.GMainTransforms
import BCHM.Session3.GMainDirection
import BCHM.Session3.GMainTermination
import BCHM.Session4.DirReplaced
import BCHM.Session4.ExDimension
import BCHM.Session5.Vertices
import Mathlib.Tactic.Linarith

/-! The two graph programs. A failure over the graph is necessary,
since a nef endpoint there allows the program over the old base to
start, and that program can only end in a flip of the original pair. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W Z : Variety k}
    {p : ℕ} [CharP k p] {K B : Divisor X} {S : Prime X}

theorem graph_second (hp : p.Prime) (input : GraphWallInput k p (topologicalKrullDim W.S))
    (a : Modification X W) (ha : NegativeFloor a K S B)
    (hd : InRange p Y) (b : Modification Y W) (hf : QFactorial Y)
    {M G C H : Divisor Y} (h : Dlt M G) {L : Divisor W}
    (g : GraphTrace b M G C H L) {m : ℝ} (hm : 0 < m)
    (hpush : PushesTo a (m • S.divisor) L)
    (v : ℝ) (hv : 0 < v) (hupper : Nef b.f (M+G+v • C))
    (hC : 0 ≤ C) (hδ : ∃ t : ℝ, 0 < t ∧ t • C ≤ Fraction G)
    (hr : Restart ⟨Y,b.f,b.projective,hf,M,G,C,h⟩ v) :
    FlipExists a K (S.divisor+B) := by
  let s : Stage W := ⟨Y,b.f,b.projective,hf,M,G,C,h⟩
  have stop (r : Run W) (he : r.s 0 = s) (hle : r.u 0 ≤ v) : ¬∀ i, (r.w i).FloorNegative := by
    intro hn
    have hd' : InRange p (r.s 0).X := by rw [he];exact hd
    have hctl : r.Controlled := by rw [Run.Controlled,he];exact ⟨hC,hδ⟩
    have hr' : Restart (r.s 0) v := by rw [he];exact hr
    exact input.restart r (by rw [he];exact dimensionOfModification b) hd' hctl v hle hr' hn
  obtain ⟨T,hT⟩ := scaled_endpoint s v hv hupper stop
  obtain ⟨d,he⟩ := T.modification b rfl
  have he' : T.φ.a.f ≫ b.f = T.φ.b.f ≫ d.f := by rw [he];exact T.φ.overBase
  obtain ⟨H',ht,_⟩ := transformUnique h.1.2.1.1 T.φ H
  have g' := GraphTrace.transform T.φ g h.1.2.1.1 d he' T.canonical T.boundary T.scaling ht
  obtain ⟨E,hE⟩ := g'.adjoint
  have hdim : topologicalKrullDim T.φ.Y.S = topologicalKrullDim Y.S :=
    (dimensionOfModification T.φ.b).symm.trans (dimensionOfModification T.φ.a)
  have hd' : InRange p T.stage.X := ⟨hd.1,hdim.trans_lt hd.2⟩
  have hn : Nef T.φ.ρ (T.K+T.B) := by
    by_contra hn
    obtain ⟨F⟩ := graph_failure hp input T.stage hd' d he g'.rat g'.scaling
      (hE.form T.φ.normal T.fac T.φ.ρ) T.upper T.positive T.nef hT hn
    exact no_second_failure T.stage F ⟨g'.effective,g'.floors,
      num_of_qprincipal T.φ.normal T.fac T.φ.ρ _ _ g'.equiv⟩
  exact graph_terminal a ha d T.φ.normal T.fac hE hm hpush g'.push g'.equiv
    T.positive (by rw [he];exact T.nef) (by rw [he];exact hn)

theorem graph_first (hp : p.Prime) (input : GraphWallInput k p (topologicalKrullDim W.S))
    (a : Modification X W) (ha : NegativeFloor a K S B)
    (hfail : ¬FlipExists a K (S.divisor+B))
    (hd : InRange p Y) (b : Modification Y W) (hf : QFactorial Y)
    (d : Modification Y Z) (e : Modification Z W) (hde : d.f ≫ e.f = b.f)
    (hz : IsNormal Z.S) {A : Divisor Z} (hA : AmpleCartier e.f A)
    {M G H : Divisor Y} (hh : PullsTo d A H)
    {L : Divisor W} {m : ℝ} (hm : 0 < m) (hpush : PushesTo a (m • S.divisor) L)
    {v : ℝ} (hv : 0 < v) (n : ℕ) (hn : topologicalKrullDim Y.S = n)
    (hlarge : 2*((n:ℝ)-1) ≤ v)
    (g : GraphStart b M G H v) (tr : GraphTrace b M g.G g.C H L) :
    ∃ (D : Divisor Y) (T : ExceptionalState ⟨Y,d.f,d.projective,hf,M,g.G,D,g.pair⟩)
      (F : GraphFailure T.stage), RationalDiv T.B ∧ InRange p T.φ.Y := by
  have hy := g.pair.1.2.1.1
  have ha' : AmpleFraction d.f g.G :=
    ⟨g.A,g.positive,graph_ample_over d e hy hf (by rw [hde];exact g.ample),g.small⟩
  obtain ⟨D,u,hD,hD',hδ,hu,hupper⟩ := fractional_scaling_start d hy M g.G
    g.pair.1.2.1.2.2 g.rat ha'
  let s : Stage Z := ⟨Y,d.f,d.projective,hf,M,g.G,D,g.pair⟩
  have stop (r : Run Z) (he : r.s 0 = s) (_ : r.u 0 ≤ u) : ¬∀ i, (r.w i).FloorNegative := by
    apply input.stop r (by rw [he];exact dimensionOfModification b)
    · rw [he];exact hd
    · rw [Run.Controlled,he];exact ⟨hD',hδ⟩
    · rw [he];exact hD
    · rw [he];exact ha'
  obtain ⟨T,hT⟩ := scaled_endpoint s u hu hupper stop
  obtain ⟨d',he⟩ := T.modification d rfl
  let b' := composeModification d' e
  have hdiagram : T.φ.a.f ≫ b.f = T.φ.b.f ≫ b'.f := by
    have he' : T.φ.a.f ≫ d.f = T.φ.b.f ≫ d'.f := by rw [he];exact T.φ.overBase
    change T.φ.a.f ≫ b.f = T.φ.b.f ≫ d'.f ≫ e.f
    rw [← hde,← Category.assoc,he',Category.assoc]
  obtain ⟨H',hh',_,_⟩ := pullbackExists hz T.φ.normal d' A (realCartier hA.1)
  have hH := equal_pulls_graph T.φ d d' (by rw [he];exact T.φ.overBase)
    hy hz (realCartier hA.1) hh hh'
  obtain ⟨C',ht,_⟩ := transformUnique hy T.φ g.C
  have hC := hH.move hy (realCartierOfFactorial hf _) g.scaling ht
  have g' := GraphTrace.transform T.φ tr hy b' hdiagram T.canonical T.boundary ht (hH.transform hy)
  have hdim : topologicalKrullDim T.φ.Y.S = topologicalKrullDim Y.S :=
    (dimensionOfModification T.φ.b).symm.trans (dimensionOfModification T.φ.a)
  have hd' : InRange p T.φ.Y := ⟨hd.1,hdim.trans_lt hd.2⟩
  have hn' : ¬Nef T.φ.ρ (T.K+T.B) := by
    intro ht'
    have hupper' := g'.upper (input.length (dimensionOfModification b') hd') n (hdim.trans hn) T.fac T.pair d' e rfl hz hA hh'
      (by rw [he];exact ht') v hlarge
    obtain ⟨hc,hδ'⟩ := transform_reserve T.φ ht T.boundary g.effective g.reserve
    exact hfail (graph_second hp input a ha hd' b' T.fac T.pair g' hm hpush v hv hupper'
      hc hδ' (g.restart hf T.φ _ b' hdiagram T.fac T.pair rfl T.canonical T.boundary T.comparison hC))
  obtain ⟨E,hE⟩ := g'.adjoint
  have hrD : RationalDiv D := Session5.ratOfQC ⟨1,one_pos,by simpa using hD.1⟩
  have hrT : RationalDiv T.C := rational_transform (a := d) hy T.φ T.scaling hrD
  obtain ⟨F⟩ := graph_failure hp (input.atDim (dimensionOfModification e)) T.stage hd' d' he g'.rat hrT
    (hE.form T.φ.normal T.fac T.φ.ρ) T.upper T.positive T.nef hT hn'
  exact ⟨D,T,F,g'.rat,hd'⟩

end BCHM.Graphs
end
