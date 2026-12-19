module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.DirGeography
import BCHM.Session4.ExThreshold
public import BCHM.BasePointFree
public import BCHM.Session4.DirTail
import BCHM.Session4.Lengths
import BCHM.Session4.DirDimension
import BCHM.Session4.DirWall
import BCHM.Session4.ExPullback
import BCHM.Session5.Cancellation
import BCHM.Session5.Ample
import BCHM.Session5.Relative
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
public import BCHM.Session4.DirStep

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

namespace Scaling

def OfFibreType (s : Stage U) (u : ℝ) : Prop :=
  ∃ (Z : Variety k) (f : s.X.S ⟶ Z.S) (q : Z.S ⟶ U.S),
    Contraction f ∧ ProjectiveOver q ∧ f ≫ q = s.π ∧ RankOne f ∧
    topologicalKrullDim Z.S < topologicalKrullDim s.X.S ∧ Ample f (-s.D) ∧
    Nef s.π (s.D+u • s.C) ∧ ∃ H, Restricts f H (s.D+u • s.C)

/-- A finite initial segment. Only the indices through m carry data. -/
def Segment (s : ℕ → Stage U) (v : ℕ → ℝ) (m : ℕ) : Prop :=
  (∀ i ≤ m, KltPair (s i).K (s i).B ∧ 0 < v i ∧ Nef (s i).π ((s i).D+v i • (s i).C)) ∧
    ∀ i < m, v (i+1) ≤ v i ∧ Nonempty (Wall (s i) (s (i+1)) (v (i+1)))

variable [alg : IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [ch : CharP k p] (hp : p.Prime)
include alg ch hp

open Session1

-- @proof close:wall | 12229 | hard
/-- A nef upper endpoint represented numerically by an lc adjoint is
sufficient for wall attainment. This is the form available along an ample
scaling program, after diluting the initial representative. -/
theorem attainedWall (s : Stage U) (hr : InScope p s.X)
    (v : ℝ) (hv : 0 < v) (hn : Nef s.π (s.D+v • s.C)) (hneg : ¬ Nef s.π s.D)
    (hrep : ∃ G, LC s.K G ∧ NumEq s.π (s.K+G) (s.D+v • s.C)) :
    ∃ (u : ℝ) (α : CurveClass s.X), 0 < u ∧ u ≤ v ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ Nef s.π (s.D+t • s.C)} u ∧
      Extremal s.π α ∧ α s.D < 0 ∧ α (s.D+u • s.C) = 0 := by
  obtain ⟨G,hg,he⟩ := hrep
  let C := v⁻¹ • (G-s.B)
  have hC : s.B + v • C = G := by
    rw [show v • C = G-s.B from smul_inv_smul₀ hv.ne' _,add_sub_cancel]
  have hx := s.pair.1.2.1.1
  have hd := realCartierOfFactorial s.fac s.D
  have h₁ := realCartierOfFactorial s.fac C
  have h₂ := realCartierOfFactorial s.fac s.C
  have hnum : NumEq s.π (s.D+v • C) (s.D+v • s.C) := by
    change NumEq s.π (s.K+s.B+v • C) _
    rw [add_assoc,hC]
    exact he
  have hdeg (t : ℝ) (Z : Curve s.X) (hZ : Z.Vertical s.π) :
      degree Z (s.D+t • C) = degree Z (s.D+t • s.C) := by
    have h := degree_eq hx (realAdd hd (realSmul h₁ v)) hn.1 hnum hZ
    rw [linearDegree hx _ _ _ _ hd h₁,linearDegree hx _ _ _ _ hd h₂] at h ⊢
    rw [mul_left_cancel₀ hv.ne' (add_left_cancel h)]
  have hiff (t : ℝ) : Nef s.π (s.D+t • C) ↔ Nef s.π (s.D+t • s.C) := by
    rw [nefCurveCriterion _ s.proj hx _ (realAdd hd (realSmul h₁ t)),
      nefCurveCriterion _ s.proj hx _ (realAdd hd (realSmul h₂ t))]
    exact forall_congr' fun Z => forall_congr' fun hZ => by rw [hdeg t Z hZ]
  obtain ⟨u,α,hu,huv,hmin,hα,hneg',hatt⟩ :=
    Session4.lcScalingThreshold hp hr s.proj s.K s.B C v hv s.pair.1
      (hC.symm ▸ hg) ((hiff v).mpr hn) hneg
  refine ⟨u,α,hu,huv,⟨⟨hu.le,(hiff u).mp hmin.1.2⟩,
    fun t ht => hmin.2 ⟨ht.1,(hiff t).mpr ht.2⟩⟩, hα,hneg',?_⟩
  exact (cone_eq (realAdd hd (realSmul h₁ u)) (realAdd hd (realSmul h₂ u))
    (hdeg u) hα.1).symm.trans hatt

end Scaling
end BCHM
end
end

/-! The upper endpoint of every finite segment has a klt representative
obtained by transporting a dilution from the initial model. When the
original adjoint is pseudo-effective, carry its big-boundary representative
at parameter zero as well. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Scaling
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}
    {r s t : Stage U} {v u : ℝ} {p : ℕ} [InductionBound.{u} p] [CharP k p]

def PositiveAt (s : Stage U) (u : ℝ) : Prop :=
  ∃ G, KltPair s.K G ∧ Big s.π G ∧ RelLinEq s.π (s.K+G) (s.D+u • s.C)

def AtZero (s : Stage U) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ G, KltPair s.K G ∧ Big s.π G ∧ RelLinEq s.π (s.K+G) (c • s.D)

structure Ready (p : ℕ) [InductionBound.{u} p] (r s : Stage U) (v : ℝ) : Prop where
  dim : InScope p s.X
  klt : KltPair s.K s.B
  pos : 0 < v
  nef : Nef s.π (s.D+v • s.C)
  scaled : ∀ u : ℝ, 0 < u → u ≤ v → PositiveAt s u
  origin : PseudoEffective r.π r.D → AtZero s ∧ ∀ x : ℝ, 0 < x → Big s.π (s.D+x • s.C)
  backwards : PseudoEffective s.π s.D → PseudoEffective r.π r.D

theorem ready_initial (hp : p.Prime) (hr : InScope p s.X) (hk : KltPair s.K s.B)
    (ha : Ample s.π s.C) (hv : 0 < v) (hn : Nef s.π (s.D+v • s.C))
    (h : ¬ PseudoEffective s.π s.D ∨ Big s.π s.B ∨ Big s.π s.D) :
    Ready p s s v := by
  refine ⟨hr,hk,hv,hn,fun u hu _ => Directed.positive_representative hp s hk ha u hu,
    fun he => ⟨?_,fun x hx => he.2 s.C ha x hx⟩,id⟩
  rcases h.resolve_left (not_not.mpr he) with hb|hb
  · exact ⟨1,one_pos,_,hk,hb,by rw [one_smul]⟩
  obtain ⟨G,t,_,ht,hG,hb,he,_⟩ := bigPerturbation hp hr.inRange s.proj s.fac _ _ hk hb
  exact ⟨1+t,add_pos one_pos ht,G,hG,hb,he⟩

theorem earlier_pseudo (w : Wall s t u) (hu : 0 < u) (h : PseudoEffective t.π t.D) :
    PseudoEffective s.π s.D := by
  obtain ⟨M,N,hm,hn,hle⟩ := Directed.wall_effective w 0 hu.le hu
  rw [zero_smul,add_zero] at hm hn
  have hx := s.pair.1.2.1.1
  have hy := t.pair.1.2.1.1
  have hd := s.pair.1.2.1.2.2
  have hpull := (birationalPositivity _ t.proj hy w.b w.normal _ _ h.1 hn).2.mp h
  apply (birationalPositivity _ s.proj hx w.a w.normal _ _ hd hm).2.mpr
  rw [show w.a.f ≫ s.π = w.b.f ≫ t.π from (Directed.wallMark w).overBase]
  refine ⟨pullRCartier w.a hx w.normal hd hm,fun A ha ε hε => ?_⟩
  obtain ⟨L,hl,he⟩ := hpull.2 A ha ε hε
  exact ⟨L,hl,he.trans (add_le_add_left hle _)⟩

theorem Ready.next (hp : p.Prime) (h : Ready p r s v) (hu : 0 < u) (hle : u ≤ v)
    (w : Wall s t u) (hk : KltPair t.K t.B) (hn : Nef t.π (t.D+u • t.C)) :
    Ready p r t u := by
  have hr : InScope p t.X := by
    obtain ⟨m,hm,_⟩ := hk.1.2.1
    obtain ⟨n,hn,_⟩ := h.klt.1.2.1
    have he := Directed.dimension_eq_of_field_equiv hp (w.b.pull.trans w.a.pull.symm)
      ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨h.dim.1,he.trans_lt h.dim.2⟩
  refine ⟨hr,hk,hu,hn,?_,?_,fun hh => h.backwards (earlier_pseudo w hu hh)⟩
  · intro x hx hxu
    obtain ⟨G,hG,hb,he⟩ := h.scaled x hx (hxu.trans hle)
    obtain ⟨F,hF,hb,hl⟩ := Directed.push_limit w hu hxu one_pos G hG hb (by rwa [one_smul])
    exact ⟨F,hF,hb,by rwa [one_smul] at hl⟩
  intro he
  obtain ⟨⟨c,hc,G,hG,hb,hlin⟩,hbig⟩ := h.origin he
  obtain ⟨F,hF,hb,hl⟩ := Directed.push_limit w hu hu.le hc G hG hb
    (by rwa [zero_smul,add_zero])
  rw [zero_smul,add_zero] at hl
  refine ⟨⟨c,hc,F,hF,hb,hl⟩,fun x hx =>
    bigTransform s.proj h.klt.1.1 (Directed.wallMark w) _ _ (hbig x hx) ?_⟩
  intro E P Q hP hQ
  change t.D Q + x • t.C Q = s.D P + x • s.C P
  rw [Directed.wall_adj w E P Q hP hQ,w.scaling E P Q hP hQ]

theorem semiampleAtZero (hp : p.Prime) (hr : InScope p s.X)
    (h : AtZero s) (hn : Nef s.π s.D) : Semiample s.π s.D := by
  obtain ⟨c,hc,G,hG,hb,he⟩ := h
  have hx := hG.1.1
  have hnef : Nef s.π (s.K+G) := by
    apply (nefCurveCriterion _ s.proj hx _ hG.1.2.2).mpr
    intro C hv
    rw [degree_eq hx hG.1.2.2 (realSmul hn.1 c)
      (numericalOfLinear _ s.proj hx _ _ he) hv, degree_smul hx C hn.1]
    exact mul_nonneg hc.le ((nefCurveCriterion _ s.proj hx _ hn.1).mp hn C hv)
  obtain ⟨n,hd,_⟩ := hG.1.2.1
  have hlen : LengthIn k n := by
    intro X Y π hπ heq _ K B h α hα hneg
    have hX : InScope p X := ⟨hr.1,(heq.trans hd.symm).trans_lt hr.2⟩
    obtain ⟨C,hv,_,hray,hn⟩ := (realLength hp hX hπ heq K B (lcOfKlt h) α hα hneg).1
    exact ⟨C,hv,hray,hn⟩
  obtain ⟨m,b,L,D,hlin,hL⟩ := nefVertices n hd s.proj hp hr.inRange hlen s.fac s.K G hG hb hnef
  apply Session5.scaledSemiample hc _ he
  refine ⟨m+1,b,L,fun i => ?_,hlin⟩
  obtain ⟨hi,hD,_,hq,hn,ha,_⟩ := hL i
  refine ⟨hi,(BPF.relativeBasePointFree hp hr _ s.proj _ _ _
    ⟨hD,hq,hn,1,one_pos,?_⟩).1⟩
  rw [one_smul]
  exact ⟨Session5.nefOfAmple ha,_,ha,le_rfl⟩

end BCHM.Scaling
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Scaling
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k}
    {r s t : Stage U} {v u : ℝ} {p : ℕ} [InductionBound.{u} p] [CharP k p]

private def Finished (r t : Stage U) (v : ℝ) : Prop :=
  (PseudoEffective r.π r.D → Nef t.π t.D ∧ Semiample t.π t.D) ∧
  (¬ PseudoEffective r.π r.D → ∃ u, 0 < u ∧ u ≤ v ∧ OfFibreType t u)

private def Finishable (r s : Stage U) (v : ℝ) : Prop :=
  ∃ (T : ℕ → Stage U) (b : ℕ → ℝ) (m : ℕ), T 0 = s ∧ b 0 = v ∧ Segment T b m ∧
    Finished r (T m) (b m)

private theorem finish_now (h : Ready p r s v) (he : Finished r s v) :
    Finishable r s v := by
  exact ⟨fun _ => s,fun _ => v,0,rfl,rfl,⟨fun _ _ => ⟨h.klt,h.pos,h.nef⟩,
    fun i hi => (Nat.not_lt_zero _ hi).elim⟩,he⟩

private theorem finish_prepend (h : Ready p r s v) (hle : u ≤ v)
    (w : Wall s t u) (he : Finishable r t u) : Finishable r s v := by
  obtain ⟨T,b,m,rfl,rfl,⟨hst,hw⟩,he⟩ := he
  let T' : ℕ → Stage U := fun i => Nat.casesOn i s T
  let b' : ℕ → ℝ := fun i => Nat.casesOn i v b
  refine ⟨T',b',m+1,rfl,rfl,⟨?_,?_⟩,he⟩
  · rintro (_|i) hi
    · exact ⟨h.klt,h.pos,h.nef⟩
    exact hst i (Nat.le_of_succ_le_succ hi)
  · rintro (_|i) hi
    · exact ⟨hle,⟨w⟩⟩
    exact hw i (Nat.lt_of_succ_lt_succ hi)

private structure Unfinished (p : ℕ) [InductionBound.{u} p] (r : Stage U) where
  s : Stage U
  v : ℝ
  h : Ready p r s v
  bad : ¬ Finishable r s v

/-- Turning an endlessly extensible sequence of bad stages into a Run
requires a shift of one index. The step out of each stage has the next
upper parameter. -/
private theorem finite_chain (hp : p.Prime) (hr : Ready p r r v)
    (ha : Ample r.π r.C)
    (h : ¬ PseudoEffective r.π r.D ∨ Big r.π r.B ∨ Big r.π r.D)
    (step : ∀ (s : Stage U) (x : ℝ), Ready p r s x → Finished r s x ∨
      ∃ (t : Stage U) (y : ℝ), y ≤ x ∧ Nonempty (Wall s t y) ∧ Ready p r t y) :
    Finishable r r v := by
  by_contra hbad
  have next (x : Unfinished p r) : ∃ y : Unfinished p r, y.v ≤ x.v ∧
      Nonempty (Wall x.s y.s y.v) := by
    rcases step x.s x.v x.h with he|⟨t,y,hy,⟨w⟩,ht⟩
    · exact (x.bad (finish_now x.h he)).elim
    exact ⟨⟨t,y,ht,fun h => x.bad (finish_prepend x.h hy w h)⟩,hy,⟨w⟩⟩
  let a : ℕ → Unfinished p r := Nat.rec (motive := fun _ => Unfinished p r)
    ⟨r,v,hr,hbad⟩ (fun _ x => (next x).choose)
  have hn (i : ℕ) : (a (i+1)).v ≤ (a i).v ∧ Nonempty (Wall (a i).s (a (i+1)).s (a (i+1)).v) :=
    (next (a i)).choose_spec
  let R : Run U := {
    s := fun i => (a i).s
    u := fun i => (a (i+1)).v
    pos := fun i => (a (i+1)).h.pos
    mono := antitone_nat_of_succ_le (fun i => (hn (i+1)).1)
    w := fun i => (hn i).2.some }
  exact ampleTermination hp R hr.dim hr.klt ha h

end BCHM.Scaling
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Scaling
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k}
    {r s : Stage U} {v : ℝ} {p : ℕ} [InductionBound.{u} p] [CharP k p]

-- @proof close:advance | 12242 | research
/-- A step from an upper endpoint represented by an lc adjoint. This
hypothesis is carried by a segment started with ample scaling. -/
theorem advance (hp : p.Prime) (s : Stage U) (hr : InScope p s.X)
    (hk : KltPair s.K s.B) (v : ℝ) (hv : 0 < v) (hn : Nef s.π (s.D+v • s.C))
    (hneg : ¬ Nef s.π s.D) (hrep : ∃ G, LC s.K G ∧ NumEq s.π (s.K+G) (s.D+v • s.C)) :
    ∃ u, 0 < u ∧ u ≤ v ∧ (OfFibreType s u ∨
      ∃ t : Stage U, Nonempty (Wall s t u) ∧ KltPair t.K t.B ∧ Nef t.π (t.D+u • t.C)) := by
  obtain ⟨u,α,hu,hle,hmin,hα,hneg',he⟩ :=
    attainedWall hp s hr v hv hn hneg hrep
  obtain ⟨Z,f,⟨hf,hrank,⟨q,hq,hleft⟩,_⟩,ha,hdesc⟩ :=
    contractAndDescend hp hr s.proj s.K s.B (.inl hk) α hα hneg'
  have hres := (hdesc _ hmin.1.2.1 he).1
  refine ⟨u,hu,hle,?_⟩
  by_cases hd : topologicalKrullDim Z.S < topologicalKrullDim s.X.S
  · exact .inl ⟨Z,f,q,hf,hq,hleft,hrank,hd,ha,hmin.1.2,hres⟩
  obtain ⟨a,rfl⟩ := dimension_alternative hf hk.1.1 (le_of_not_gt hd)
  exact .inr (birational_step hp hr hk hmin.1.2 a hf hrank q hq hleft ha hres)

private theorem next_or_finish (hp : p.Prime) (h : Ready p r s v) :
    Finished r s v ∨ ∃ (t : Stage U) (y : ℝ), y ≤ v ∧ Nonempty (Wall s t y) ∧ Ready p r t y := by
  by_cases hn : Nef s.π s.D
  · have horig := h.backwards ⟨hn.1,fun A ha ε hε => ⟨_,hn.2 A ha ε hε,le_rfl⟩⟩
    exact .inl ⟨fun he => ⟨hn,semiampleAtZero hp h.dim (h.origin he).1 hn⟩,
      fun he => (he horig).elim⟩
  obtain ⟨G,hG,_,he⟩ := h.scaled v h.pos le_rfl
  obtain ⟨u,hu,hle,hf|⟨t,⟨w⟩,hk,hn⟩⟩ :=
    advance hp s h.dim h.klt v h.pos h.nef hn
      ⟨G,lcOfKlt hG,numericalOfLinear _ s.proj h.klt.1.1 _ _ he⟩
  · refine .inl ⟨?_,fun _ => ⟨u,hu,hle,hf⟩⟩
    intro hpsef
    obtain ⟨Z,f,q,hc,_,hπ,_,hd,ha,_⟩ := hf
    exact (no_big_fibre hc hπ hd ha (h.origin hpsef).2).elim
  exact .inr ⟨t,u,hle,⟨w⟩,Ready.next hp h hu hle w hk hn⟩

end BCHM.Scaling
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {U : Variety k}
namespace Scaling
variable [alg : IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [ch : CharP k p] (hp : p.Prime)
include alg ch hp

-- @proof close:positive | 12257 | hard
/-- For a non-pseudo-effective adjoint every wall reached by ample scaling is
bounded away from zero by a common positive constant. -/
theorem positiveLimit (r : Run U) (hr : InScope p (r.s 0).X)
    (hk : KltPair (r.s 0).K (r.s 0).B) (ha : Ample (r.s 0).π (r.s 0).C)
    (hn : ¬ PseudoEffective (r.s 0).π (r.s 0).D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ r.u i := by
  exact Directed.positive_limit r hk ha hn

-- @proof close:endpoint | 12285 | research
/-- Starting with a Q-factorial klt pair and ample scaling in the cases used
by the induction, a finite run ends at a semiample model for pseudo-effective
adjoint, and at a Mori fibre contraction otherwise. -/
theorem endpoint (t : Stage U) (hr : InScope p t.X) (hk : KltPair t.K t.B)
    (ha : Ample t.π t.C) (b : ℝ) (hb : 0 < b) (hupper : Nef t.π (t.D+b • t.C))
    (h : ¬ PseudoEffective t.π t.D ∨ Big t.π t.B ∨ Big t.π t.D) :
    ∃ (s : ℕ → Stage U) (v : ℕ → ℝ) (m : ℕ), s 0 = t ∧ v 0 = b ∧ Segment s v m ∧
      (PseudoEffective t.π t.D → Nef (s m).π (s m).D ∧ Semiample (s m).π (s m).D) ∧
      (¬ PseudoEffective t.π t.D → ∃ u, 0 < u ∧ u ≤ v m ∧ OfFibreType (s m) u) := by
  exact finite_chain hp (ready_initial hp hr hk ha hb hupper h) ha h
    (fun _ _ hs => next_or_finish hp hs)

end Scaling
end BCHM
end

/-! A numerical obstruction to extending an arbitrary nef endpoint.
If the endpoint is strictly positive on all adjoint-negative classes,
but its degrees on curves of adjoint degree −1 get arbitrarily small,
the nef threshold is reached without an attaining negative ray. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Scaling
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k}

theorem accumulation_obstruction (s : Stage U) (hn : Nef s.π (s.D+s.C))
    (ha : ∀ ε : ℝ, 0 < ε → ∃ C : Curve s.X, C.Vertical s.π ∧
      degree C s.D = -1 ∧ degree C (s.D+s.C) < ε)
    (hp : ∀ α ∈ Cone s.π, α s.D < 0 → 0 < α (s.D+s.C)) :
    ¬ Nef s.π s.D ∧ IsLeast {t : ℝ | 0 ≤ t ∧ Nef s.π (s.D+t • s.C)} 1 ∧
    (¬ ∃ (u : ℝ) (α : CurveClass s.X), 0 < u ∧ u ≤ 1 ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ Nef s.π (s.D+t • s.C)} u ∧
      Extremal s.π α ∧ α s.D < 0 ∧ α (s.D+u • s.C) = 0) ∧
    (¬ ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ (OfFibreType s u ∨
      ∃ t : Stage U, Nonempty (Wall s t u) ∧ KltPair t.K t.B ∧ Nef t.π (t.D+u • t.C))) := by
  have hx := s.pair.1.2.1.1
  have hd := realCartierOfFactorial s.fac s.D
  have hc := realCartierOfFactorial s.fac s.C
  have hmin : IsLeast {t : ℝ | 0 ≤ t ∧ Nef s.π (s.D+t • s.C)} 1 := by
    refine ⟨⟨zero_le_one,by simpa using hn⟩,?_⟩
    rintro t ⟨ht,hnef⟩
    by_contra! hlt
    obtain ⟨C,hC,hD,hb⟩ := ha (1-t) (sub_pos.mpr hlt)
    have hb' := (nefCurveCriterion _ s.proj hx _ hnef.1).mp hnef C hC
    rw [linearDegree hx _ _ _ _ hd hc, hD] at hb'
    rw [← one_smul ℝ s.C,linearDegree hx _ _ _ _ hd hc,hD] at hb
    nlinarith only [hb',mul_le_mul_of_nonneg_left hb.le ht,sq_pos_of_ne_zero
      (sub_ne_zero.mpr hlt.ne')]
  have hbad {Z : Variety k} (f : s.X.S ⟶ Z.S) (q : Z.S ⟶ U.S)
      (hf : Contraction f) (he : f ≫ q = s.π) (hr : RankOne f) (hneg : Ample f (-s.D))
      (A : Divisor Z) (hres : Restricts f A (s.D+s.C)) : False := by
    obtain ⟨H,hH,hne,_⟩ := hr
    have hh : ∃ C : Curve s.X, C.Vertical f := by
      by_contra hem
      exact hne ⟨by rwa [sub_zero],fun C hv => (hem ⟨C,hv⟩).elim⟩
    obtain ⟨C,hC⟩ := hh
    have hv : C.Vertical s.π := by
      rw [← he]
      exact fun x y => congrArg q (hC x y)
    obtain ⟨b,hb,hdeg⟩ := Geography.positiveDegree hx _ hneg
    have hD := hb.trans_le (hdeg C hC)
    rw [degreeNeg hx C hd,neg_pos] at hD
    have hpos := hp C.cls (curve_mem hv) (by simpa [Curve.cls,hd] using hD)
    have hzero := Directed.contract_degree f hf.1 hx hf.2.1 hres C hC
    simpa [Curve.cls,hn.1,hzero] using hpos
  refine ⟨?_,hmin,?_,?_⟩
  · intro h
    exact one_pos.not_ge (hmin.2 (show (0:ℝ) ∈ _ from ⟨le_rfl,by simpa using h⟩))
  · rintro ⟨u,α,_,_,hu,hα,hD,hzero⟩
    rw [hu.unique hmin,one_smul] at hzero
    exact (hp α hα.1 hD).ne' hzero
  rintro ⟨u,hu,hle,(⟨Z,f,q,hf,_,he,hr,_,hneg,hnef,A,hres⟩ | ⟨t,⟨w⟩,_,_⟩)⟩
  · have e := le_antisymm hle (hmin.2 ⟨hu.le,hnef⟩)
    rw [e,one_smul] at hres
    exact hbad f q hf he hr hneg A hres
  obtain ⟨A,hres,_⟩ := w.descent
  have e := le_antisymm hle (hmin.2 ⟨hu.le,w.nef⟩)
  subst u
  rw [one_smul] at hres
  exact hbad w.f.f w.q w.cf w.left w.rank w.neg A hres

end BCHM.Scaling
end
