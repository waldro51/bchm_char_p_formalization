module

public import BCHM.Session3.GraphTrace
import BCHM.GraphsSteps
public import BCHM.Session3.GraphContract
public import BCHM.Session3.GraphRestart
import BCHM.Session3.GMainTransforms
import BCHM.Session3.GMainDirection
import BCHM.Session3.GMainTermination
import BCHM.Session4.ExDimension
import BCHM.Session5.Vertices
import Mathlib.Tactic.Linarith

public import BCHM.Session3.GraphClean
public import BCHM.Session3.RankPolar
import BCHM.Session2.Lower
import BCHM.Session4.ExFloorRounding
import BCHM.Session4.PreservedRay
import BCHM.Session2.ResolutionStalk
import BCHM.Session5.Ample
import Mathlib.Tactic.Abel

/-! The two programs over enlarged constants, with no rational
factoriality assumption on the scalar extension of the original variety.
The only flip input concerns rational plt floors over the enlarged field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W Z : Variety k}
    {p : ℕ} [CharP k p] {K B : Divisor X} {S : Prime X}

def PrimeFlips (k : Type u) [Field k] (p : ℕ) (d : WithBot ℕ∞) : Prop :=
  ∀ {X W : Variety k}, InRange p X → topologicalKrullDim X.S = d → ∀ (a : Modification X W)
    (S : Prime X) (K B : Divisor X), NegativeFloor a K S B → FlipExists a K (S.divisor+B)

/-- Rationally lower the other components and use the negative ray to
restore the original adjoint, as in Session 4's floor flip reduction. -/
theorem PrimeFlips.resolve {d : WithBot ℕ∞} (flips : PrimeFlips k p d) {U : Variety k}
    (s : Stage U) (hr : InRange p s.X) (hd : topologicalKrullDim s.X.S = d) (F : GraphFailure s) : False := by
  obtain ⟨S,hS,hSneg⟩ := F.crosses
  apply F.fails
  have step {X Y : Variety k} (hr : InRange p X) (he : topologicalKrullDim X.S = d) (a : Modification X Y)
      (ha : Contraction a.f) (hs : Small a) (hrank : RankOne a.f) (hf : QFactorial X)
      (K B : Divisor X) (h : Dlt K B) (hb : IsBoundary B)
      (S : Prime X) (hS : B S = 1) (hSneg : Ample a.f (-S.divisor))
      (hNeg : Ample a.f (-(K+B))) : FlipExists a K B := by
    have hx := h.1.2.1.1
    obtain ⟨G, hGe, hGB, hGq, hGS, hGlt, hGneg⟩ :=
      roundBoundaryOffFloor a.projective hx hf K B hb S hS hNeg
    have hplt := Floors.plt hf h G hGe hGB S hGlt
    let H := G-S.divisor
    have hHfix : S.divisor+H = G := by dsimp [H]; abel
    have hH₀ : H S = 0 := by simp [H, Prime.divisor, hGS]
    have hHq (Q : Prime X) (hQ : Q ≠ S) : H Q = G Q := by
      simp [H, Prime.divisor, Ne.symm hQ]
    have hHrat : RationalDiv H := by
      intro Q
      by_cases hQ : Q = S
      · subst Q
        exact ⟨0, by simp [hH₀]⟩
      · rw [hHq Q hQ]
        exact hGq Q
    have hHlt (Q : Prime X) : H Q < 1 := by
      by_cases hQ : Q = S
      · subst Q
        rw [hH₀]
        exact zero_lt_one
      · rw [hHq Q hQ]
        exact hGlt Q hQ
    have hFloor : Graphs.NegativeFloor a K S H :=
      ⟨hf, by rwa [hHfix], hHrat, hH₀, hHlt, hs, ha, hrank, hSneg,
        by rw [add_assoc, hHfix]; exact hGneg⟩
    have hflip := flips hr he a S K H hFloor
    rw [hHfix] at hflip
    obtain ⟨φ, b, J, hbf, hbs, hbc, hy, hJ, hJa⟩ := hflip
    have hsmall : SmallMap φ := by
      intro E hE
      apply Resolution.coheight_one b ha.2.1
      have hEq : b.f (φ.b.f E.val) = a.f (φ.a.f E.val) := by
        rw [hbf]
        exact congrArg (fun f : φ.W.S ⟶ Y.S => f E.val) φ.overBase.symm
      rw [hEq]
      exact hs ⟨_, hE⟩
    have hnJ : Nef φ.ρ J := by rw [← hbf]; exact Session5.nefOfAmple hJa
    obtain ⟨L, hL, _⟩ := transformUnique hx φ (K+B)
    exact ⟨φ, b, L, hbf, hbs, hbc, hy, hL, by
      rw [hbf]
      exact preservedRay a.projective hx hf hrank φ hsmall hy hGneg hNeg hJ hL hnJ⟩
  exact step hr hd F.f F.contraction F.small F.rank s.fac s.K s.B s.pair
    ⟨s.pair.1.1,s.pair.1.2.bound⟩ S hS (F.anti S hSneg) F.negative

def NefSmall (J : Divisor W) : Prop :=
  ∃ (Y : Variety k) (b : Modification Y W) (H : Divisor Y),
    IsNormal Y.S ∧ QFactorial Y ∧ Small b ∧ PushesTo b H J ∧ Nef b.f H

theorem nef_terminal (hw : IsNormal W.S)
    (b : Modification Y W) (hy : IsNormal Y.S) (hf : QFactorial Y)
    {M G E H C : Divisor Y} (h : GraphAdjoint b M G E)
    {L : Divisor W} {v : ℝ} (hp' : PushesTo b H L)
    (hc : QPrincipal (C-H)) (hv : 0 < v) (hu : Nef b.f (M+G+v • C))
    (hn : Nef b.f (M+G)) : NefSmall L := by
  have rc := realCartierOfFactorial hf
  have he := num_of_qprincipal hy hf b.f (M+G) E h.principal
  have he' : Nef b.f E := by
    apply (nefCurveCriterion _ b.projective hy _ (rc _)).mpr
    intro T ht
    rw [← degree_eq hy (rc _) (rc _) he ht]
    exact (nefCurveCriterion _ b.projective hy _ (rc _)).mp hn T ht
  obtain ⟨hz,hs⟩ := smallEndpoint b hy hw E he' h.effective h.positive
  refine ⟨Y,b,H,hy,hf,hs,hp',?_⟩
  apply (nefCurveCriterion _ b.projective hy _ (rc _)).mpr
  intro T ht
  have htt := (nefCurveCriterion _ b.projective hy _ (rc _)).mp hu T ht
  rw [linearDegree hy T _ _ v (rc _) (rc _),degree_eq hy (rc _) (rc _) he ht,hz,
    degreeZero hy T,zero_add,degree_eq hy (rc _) (rc _)
      (num_of_qprincipal hy hf b.f C H hc) ht] at htt
  exact nonneg_of_mul_nonneg_right htt hv

theorem ground_second (hp : p.Prime) (input : GraphWallInput k p (topologicalKrullDim W.S))
    (hw : IsNormal W.S)
    (hd : InRange p Y) (b : Modification Y W) (hf : QFactorial Y)
    {M G C H : Divisor Y} (h : Dlt M G) {L : Divisor W}
    (g : GraphTrace b M G C H L)
    (v : ℝ) (hv : 0 < v) (hupper : Nef b.f (M+G+v • C))
    (hC : 0 ≤ C) (hδ : ∃ t : ℝ, 0 < t ∧ t • C ≤ Fraction G)
    (hr : Restart ⟨Y,b.f,b.projective,hf,M,G,C,h⟩ v) :
    NefSmall L := by
  let s : Stage W := ⟨Y,b.f,b.projective,hf,M,G,C,h⟩
  have stop (r : Run W) (he : r.s 0 = s) (hle : r.u 0 ≤ v) : ¬∀ i, (r.w i).FloorNegative := by
    exact input.restart r (by rw [he]; exact dimensionOfModification b)
      (by rw [he]; exact hd) (by rw [Run.Controlled,he]; exact ⟨hC,hδ⟩)
      v hle (by rw [he]; exact hr)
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
  exact nef_terminal hw d T.φ.normal T.fac hE g'.push g'.equiv
    T.positive (by rw [he];exact T.nef) (by rw [he];exact hn)

theorem ground_program (hp : p.Prime) (input : GraphWallInput k p (topologicalKrullDim W.S))
    (hw : IsNormal W.S)
    (flips : PrimeFlips k p (topologicalKrullDim W.S))
    (hd : InRange p Y) (b : Modification Y W) (hf : QFactorial Y)
    (d : Modification Y Z) (e : Modification Z W) (hde : d.f ≫ e.f = b.f)
    (hz : IsNormal Z.S) {A : Divisor Z} (hA : AmpleCartier e.f A)
    {M G H : Divisor Y} (hh : PullsTo d A H)
    {L : Divisor W}
    {v : ℝ} (hv : 0 < v) (n : ℕ) (hn : topologicalKrullDim Y.S = n)
    (hlarge : 2*((n:ℝ)-1) ≤ v)
    (g : GraphStart b M G H v) (tr : GraphTrace b M g.G g.C H L) :
    NefSmall L := by
  have hy := g.pair.1.2.1.1
  have ha' : AmpleFraction d.f g.G :=
    ⟨g.A,g.positive,graph_ample_over d e hy hf (by rw [hde];exact g.ample),g.small⟩
  obtain ⟨D,u,hD,hD',hδ,hu,hupper⟩ := fractional_scaling_start d hy M g.G
    g.pair.1.2.1.2.2 g.rat ha'
  let s : Stage Z := ⟨Y,d.f,d.projective,hf,M,g.G,D,g.pair⟩
  have stop (r : Run Z) (he : r.s 0 = s) (_ : r.u 0 ≤ u) : ¬∀ i, (r.w i).FloorNegative := by
    apply input.stop r (by rw [he]; exact dimensionOfModification b)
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
  by_cases ht' : Nef T.φ.ρ (T.K+T.B)
  · have hupper' := g'.upper (input.length (dimensionOfModification b') hd') n (hdim.trans hn) T.fac T.pair d' e rfl hz hA hh'
      (by rw [he];exact ht') v hlarge
    obtain ⟨hc,hδ'⟩ := transform_reserve T.φ ht T.boundary g.effective g.reserve
    exact ground_second hp input hw hd' b' T.fac T.pair g' v hv hupper'
      hc hδ' (g.restart hf T.φ _ b' hdiagram T.fac T.pair rfl T.canonical T.boundary T.comparison hC)
  obtain ⟨E,hE⟩ := g'.adjoint
  have hrD : RationalDiv D := Session5.ratOfQC ⟨1,one_pos,by simpa using hD.1⟩
  have hrT : RationalDiv T.C := rational_transform (a := d) hy T.φ T.scaling hrD
  have hzdim : GraphWallInput k p (topologicalKrullDim Z.S) := by
    rw [dimensionOfModification e]
    exact input
  obtain ⟨F⟩ := graph_failure hp hzdim T.stage hd' d' he g'.rat hrT
    (hE.form T.φ.normal T.fac T.φ.ρ) T.upper T.positive T.nef hT ht'
  exact (flips.resolve T.stage hd' (hdim.trans (dimensionOfModification b)) F).elim

end BCHM.Graphs
end
