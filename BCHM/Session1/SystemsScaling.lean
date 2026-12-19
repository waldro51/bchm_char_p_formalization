module

public import BCHM.Session1.SystemsScalingStep
import BCHM.Session1.SystemsScalingThreshold
import BCHM.Session1.SystemsExtract
import BCHM.Session4.DirRepresentative
import BCHM.Session4.ExDimension
import BCHM.Bridge
public import BCHM.Session4.DirTail
import BCHM.Session4.DirDimension
import BCHM.Session4.DirWall
import BCHM.Session4.ExPullback
import BCHM.Session5.Cancellation
import BCHM.Session5.Ample
import BCHM.Session5.Relative
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
/-! Scaling in the dimension of the marked system. In Session 4's
finite-segment argument, every stage has exactly the original dimension.
We keep that equality in `Ready` to use the same program at each wall. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

namespace MarkedScaling

def OfFibreType (s : Stage U) (u : ℝ) : Prop :=
  ∃ (Z : Variety k) (f : s.X.S ⟶ Z.S) (q : Z.S ⟶ U.S),
    Contraction f ∧ ProjectiveOver q ∧ f ≫ q = s.π ∧ RankOne f ∧
    topologicalKrullDim Z.S < topologicalKrullDim s.X.S ∧ Ample f (-s.D) ∧
    Nef s.π (s.D+u • s.C) ∧ ∃ H, Restricts f H (s.D+u • s.C)

/-- A finite initial segment. Only the indices through m carry data. -/
def Segment (s : ℕ → Stage U) (v : ℕ → ℝ) (m : ℕ) : Prop :=
  (∀ i ≤ m, KltPair (s i).K (s i).B ∧ 0 < v i ∧ Nef (s i).π ((s i).D+v i • (s i).C)) ∧
    ∀ i < m, v (i+1) ≤ v i ∧ Nonempty (Wall (s i) (s (i+1)) (v (i+1)))

variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p] (hp : p.Prime)
include alg ch hp

open Session1

/-- A nef upper endpoint represented numerically by an lc adjoint is
sufficient for wall attainment. This is the form available along an ample
scaling program, after diluting the initial representative. -/
theorem attainedWallOfRepresentative (s : Stage U) {n : ℕ} (pr : Program k n)
    (hdim : topologicalKrullDim s.X.S = n)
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
    lcScalingThreshold hp pr hdim s.proj s.K s.B C v hv s.pair.1
      (hC.symm ▸ hg) ((hiff v).mpr hn) hneg
  refine ⟨u,α,hu,huv,⟨⟨hu.le,(hiff u).mp hmin.1.2⟩,
    fun t ht => hmin.2 ⟨ht.1,(hiff t).mpr ht.2⟩⟩, hα,hneg',?_⟩
  exact (cone_eq (realAdd hd (realSmul h₁ u)) (realAdd hd (realSmul h₂ u))
    (hdeg u) hα.1).symm.trans hatt

end MarkedScaling
end BCHM
end
end

/-! The upper endpoint of every finite segment has a klt representative
obtained by transporting a dilution from the initial model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.MarkedScaling
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}
    {r s t : Stage U} {v u : ℝ} {p : ℕ} [CharP k p]

def PositiveAt (s : Stage U) (u : ℝ) : Prop :=
  ∃ G, KltPair s.K G ∧ Big s.π G ∧ RelLinEq s.π (s.K+G) (s.D+u • s.C)

structure Ready (p : ℕ) (r s : Stage U) (v : ℝ) : Prop where
  dim : InRange p s.X
  hdim : topologicalKrullDim s.X.S = topologicalKrullDim r.X.S
  klt : KltPair s.K s.B
  pos : 0 < v
  nef : Nef s.π (s.D+v • s.C)
  scaled : ∀ u : ℝ, 0 < u → u ≤ v → PositiveAt s u
  origin : PseudoEffective r.π r.D → ∀ x : ℝ, 0 < x → Big s.π (s.D+x • s.C)
  backwards : PseudoEffective s.π s.D → PseudoEffective r.π r.D

theorem ready_initial (hp : p.Prime) (hr : InRange p s.X) (hk : KltPair s.K s.B)
    (ha : Ample s.π s.C) (hv : 0 < v) (hn : Nef s.π (s.D+v • s.C)) :
    Ready p s s v := by
  refine ⟨hr,rfl,hk,hv,hn,?_,fun he x hx => he.2 s.C ha x hx,id⟩
  intro u hu _
  have hlt (P : Prime s.X) : s.B P ≠ 1 := by
    obtain ⟨d,hd,h⟩ := Bounded.discPositive hk hk.1.1 (Modification.identity s.X) P
    rw [Bounded.onSource hk.1 hk.1.1 h P rfl]
    exact (sub_lt_self _ hd).ne
  have hau : Ample s.π (u • s.C) := by
    obtain ⟨n,c,L,hl,he⟩ := ha
    exact ⟨n,fun i => u * c i,L,fun i => ⟨mul_pos hu (hl i).1,(hl i).2⟩,
      by rw [he];simp only [Finset.smul_sum,mul_smul]⟩
  obtain ⟨G,hG,hb,n,c,L,hl,he⟩ := Directed.add_ample_klt hp s.proj s.pair hlt _ hau
  exact ⟨G,hG,hb,n,fun i => -c i,L,hl,by rw [← neg_sub,he];simp [Finset.sum_neg_distrib]⟩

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
  have he := (dimensionOfModification w.b).symm.trans (dimensionOfModification w.a)
  have hr : InRange p t.X := ⟨h.dim.1,he.trans_lt h.dim.2⟩
  refine ⟨hr,he.trans h.hdim,hk,hu,hn,?_,?_,fun hh => h.backwards (earlier_pseudo w hu hh)⟩
  · intro x hx hxu
    obtain ⟨G,hG,hb,he⟩ := h.scaled x hx (hxu.trans hle)
    obtain ⟨F,hF,hb,hl⟩ := Directed.push_limit w hu hxu one_pos G hG hb (by rwa [one_smul])
    exact ⟨F,hF,hb,by rwa [one_smul] at hl⟩
  intro he x hx
  apply bigTransform s.proj h.klt.1.1 (Directed.wallMark w) _ _ (h.origin he x hx)
  intro E P Q hP hQ
  change t.D Q + x • t.C Q = s.D P + x • s.C P
  rw [Directed.wall_adj w E P Q hP hQ,w.scaling E P Q hP hQ]

end BCHM.MarkedScaling
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.MarkedScaling
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k}
    {r s t : Stage U} {v u : ℝ} {p : ℕ} [CharP k p]

private def Finished (r t : Stage U) (v : ℝ) : Prop :=
  (PseudoEffective r.π r.D → Nef t.π t.D) ∧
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

private structure Unfinished (p : ℕ) (r : Stage U) where
  s : Stage U
  v : ℝ
  h : Ready p r s v
  bad : ¬ Finishable r s v

/-- Turning an endlessly extensible sequence of bad stages into a Run
requires a shift of one index. The step out of each stage has the next
upper parameter. -/
private theorem finite_chain (hp : p.Prime) (hr : Ready p r r v)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim r.X.S ≤ n₀)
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
  obtain ⟨n,hd,_⟩ := hr.klt.1.2.1
  have hle : n ≤ n₀ := Nat.cast_le.mp (hd.symm.trans_le hd₀)
  exact (pr k n hle).scaling R hd hr.klt ha h

end BCHM.MarkedScaling
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.MarkedScaling
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k}
    {r s : Stage U} {v : ℝ} {p : ℕ} [CharP k p]

/-- A step from an upper endpoint represented by an lc adjoint. This
hypothesis is carried by a segment started with ample scaling. -/
theorem advanceOfRepresentative (hp : p.Prime) (s : Stage U)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim s.X.S ≤ n₀)
    (hk : KltPair s.K s.B) (v : ℝ) (hv : 0 < v) (hn : Nef s.π (s.D+v • s.C))
    (hneg : ¬ Nef s.π s.D) (hrep : ∃ G, LC s.K G ∧ NumEq s.π (s.K+G) (s.D+v • s.C)) :
    ∃ u, 0 < u ∧ u ≤ v ∧ (OfFibreType s u ∨
      ∃ t : Stage U, Nonempty (Wall s t u) ∧ KltPair t.K t.B ∧ Nef t.π (t.D+u • t.C)) := by
  obtain ⟨n,hdim,_⟩ := hk.1.2.1
  have hle' : n ≤ n₀ := Nat.cast_le.mp (hdim.symm.trans_le hd₀)
  have prog := pr k n hle'
  obtain ⟨u,α,hu,hle,hmin,hα,hneg',he⟩ :=
    attainedWallOfRepresentative hp s prog hdim v hv hn hneg hrep
  obtain ⟨Z,f,⟨hf,hrank,⟨q,hq,hleft⟩,_⟩,ha,hdesc⟩ :=
    prog.contract s.π s.proj hdim s.K s.B (.inl hk) α hα hneg'
  have hres := (hdesc _ hmin.1.2.1 he).1
  refine ⟨u,hu,hle,?_⟩
  by_cases hd : topologicalKrullDim Z.S < topologicalKrullDim s.X.S
  · exact .inl ⟨Z,f,q,hf,hq,hleft,hrank,hd,ha,hmin.1.2,hres⟩
  obtain ⟨a,rfl⟩ := Scaling.dimension_alternative hf hk.1.1 (le_of_not_gt hd)
  exact .inr (birational_step prog hdim hk hmin.1.2 a hf hrank q hq hleft ha hres)

private theorem next_or_finish (hp : p.Prime) (h : Ready p r s v)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim r.X.S ≤ n₀) :
    Finished r s v ∨ ∃ (t : Stage U) (y : ℝ), y ≤ v ∧ Nonempty (Wall s t y) ∧ Ready p r t y := by
  by_cases hn : Nef s.π s.D
  · have horig := h.backwards ⟨hn.1,fun A ha ε hε => ⟨_,hn.2 A ha ε hε,le_rfl⟩⟩
    exact .inl ⟨fun _ => hn,
      fun he => (he horig).elim⟩
  obtain ⟨G,hG,_,he⟩ := h.scaled v h.pos le_rfl
  obtain ⟨u,hu,hle,hf|⟨t,⟨w⟩,hk,hn⟩⟩ :=
    advanceOfRepresentative hp s pr (h.hdim.le.trans hd₀) h.klt v h.pos h.nef hn
      ⟨G,Bounded.kltSubLC hG,numericalOfLinear _ s.proj h.klt.1.1 _ _ he⟩
  · refine .inl ⟨?_,fun _ => ⟨u,hu,hle,hf⟩⟩
    intro hpsef
    obtain ⟨Z,f,q,hc,_,hπ,_,hd,ha,_⟩ := hf
    exact (no_big_fibre hc hπ hd ha (h.origin hpsef)).elim
  exact .inr ⟨t,u,hle,⟨w⟩,Ready.next hp h hu hle w hk hn⟩

end BCHM.MarkedScaling
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {U : Variety k}
namespace MarkedScaling
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p] (hp : p.Prime)
include alg ch hp

/-- A finite segment suffices for transporting marked primes. In the
pseudo-effective case the final adjoint is nef. In the other case we
obtain a fibre type contraction. -/
theorem endpoint (t : Stage U) (hr : InRange p t.X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim t.X.S ≤ n₀) (hk : KltPair t.K t.B)
    (ha : Ample t.π t.C) (b : ℝ) (hb : 0 < b) (hupper : Nef t.π (t.D+b • t.C))
    (h : ¬ PseudoEffective t.π t.D ∨ Big t.π t.B ∨ Big t.π t.D) :
    ∃ (s : ℕ → Stage U) (v : ℕ → ℝ) (m : ℕ), s 0 = t ∧ v 0 = b ∧ Segment s v m ∧
      (PseudoEffective t.π t.D → Nef (s m).π (s m).D) ∧
      (¬ PseudoEffective t.π t.D → ∃ u, 0 < u ∧ u ≤ v m ∧ OfFibreType (s m) u) := by
  exact finite_chain hp (ready_initial hp hr hk ha hb hupper) pr hd₀ ha h
    (fun _ _ hs => next_or_finish hp hs pr hd₀)

end MarkedScaling
end BCHM
end
