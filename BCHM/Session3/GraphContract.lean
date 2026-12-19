module
import BCHM.Session4.ExDimension
public import BCHM.Session3.GraphRaySigns
public import BCHM.Session3.GStepsSupportRay
public import BCHM.Session3.GMainEndpoint
import BCHM.Session3.GMainWall
import BCHM.GraphsSteps
import BCHM.Session4.ExFloorWall
import BCHM.Session4.RealLength
import BCHM.Session5.Vertices
import BCHM.Numerical

/-! At the terminal stage of a floor-negative scaling program either
the adjoint is nef or there is a failed small contraction. In the latter
case every floor has nonpositive degree on the contracted ray. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {p : ℕ} [CharP k p]

/-- The two inputs from the preceding contraction and two-floor arguments. -/
structure GraphWallInput (k : Type u) [Field k] (p : ℕ) (δ : WithBot ℕ∞) : Prop where
  stop : FractionalStop k p δ
  restart : RestartStop k p δ
  length : ∀ {X : Variety k}, topologicalKrullDim X.S = δ → InRange p X → LengthOn X
  contract : ∀ {X U : Variety k}, topologicalKrullDim X.S = δ → InRange p X → QFactorial X →
    ∀ (π : X.S ⟶ U.S), ProjectiveOver π → ∀ (K B : Divisor X), Dlt K B →
    ∀ α, Extremal π α → SeesFloor B α → α (K+B) < 0 →
      ∃ (T : Variety k) (a : Modification X T) (ρ : T.S ⟶ U.S),
        a.f ≫ ρ = π ∧ ProjectiveOver ρ ∧ Contraction a.f ∧ RankOne a.f ∧
        (∀ C : Curve X, C.Vertical π → (C.Vertical a.f ↔ OnRay α C.cls)) ∧
        (∀ P : Divisor X, QCartier P → α P = 0 → Descends a.f P) ∧
        (¬ Small a → QFactorial T)
  opposite : ∀ {X T : Variety k}, topologicalKrullDim X.S = δ → InRange p X → ∀ (f : Modification X T),
    QFactorial X → Small f → Contraction f.f → RankOne f.f →
    ∀ (K B : Divisor X), Dlt K B → Ample f.f (-(K+B)) → RationalDiv B →
    ∀ (S P : Prime X), B S = 1 → Ample f.f (-S.divisor) →
      B P = 1 → Ample f.f P.divisor → FlipExists f K B

theorem GraphWallInput.atDim {δ δ' : WithBot ℕ∞} (h : GraphWallInput k p δ)
    (e : δ' = δ) : GraphWallInput k p δ' :=
  e.symm ▸ h

structure GraphFailure (s : Stage W) where
  T : Variety k
  f : Modification s.X T
  q : T.S ⟶ W.S
  overBase : f.f ≫ q = s.π
  proj : ProjectiveOver q
  small : Small f
  contraction : Contraction f.f
  rank : RankOne f.f
  ray : CurveClass s.X
  extremal : Extremal s.π ray
  curves : ∀ C : Curve s.X, C.Vertical f.f → OnRay ray C.cls
  descent : ∀ P : Divisor s.X, QCartier P → ray P = 0 → Descends f.f P
  negative : Ample f.f (-s.D)
  crosses : SeesFloor s.B ray
  nonpos : ∀ P : Prime s.X, s.B P = 1 → ray P.divisor ≤ 0
  fails : ¬FlipExists f s.K s.B
  wall : ∃ u : ℝ, 0 < u ∧ ray s.D < 0 ∧ ray (s.D+u • s.C) = 0

theorem graph_failure_wall (hp : p.Prime) (input : GraphWallInput k p (topologicalKrullDim W.S))
    (s : Stage W) (hd : InRange p s.X) (b : Modification s.X W) (he : b.f = s.π)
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

theorem graph_failure (hp : p.Prime) (input : GraphWallInput k p (topologicalKrullDim W.S))
    (s : Stage W) (hd : InRange p s.X) (b : Modification s.X W) (he : b.f = s.π)
    (hB : RationalDiv s.B) (hC : RationalDiv s.C)
    {E : Divisor s.X} (hF : FloorForm s.π s.B s.D E)
    (v : ℝ) (hv : 0 < v) (hu : Nef s.π (s.D+v • s.C))
    (hstop : ¬ ExceptionalStep s v) (hn : ¬ Nef s.π s.D) :
    Nonempty (GraphFailure s) := by
  obtain ⟨F,_⟩ := graph_failure_wall hp input s hd b he hB hC hF v hv hu hstop hn
  exact ⟨F⟩

theorem no_second_failure (s : Stage W) (F : GraphFailure s)
    {H : Divisor s.X} (hc : FloorForm s.π s.B s.C H) : False := by
  obtain ⟨u,hu,hneg,hwall⟩ := F.wall
  obtain ⟨P,hP,hpos⟩ := hc.positive_at_wall s.pair.1.2.1.1 s.fac F.extremal.1 hneg hu hwall
  exact hpos.not_ge (F.nonpos P hP)

end BCHM.Graphs
end
