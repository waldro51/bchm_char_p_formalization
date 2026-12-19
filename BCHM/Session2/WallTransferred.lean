module

public import BCHM.Session2.WallSmallModel
import BCHM.Session2.ResolutionPencilTransfer
import BCHM.Session2.ResolutionPencilExtension
import BCHM.Session2.ResolutionPencilNormalization
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.WallFirst
import BCHM.Session4.ExDimension
import BCHM.Session4.FibreDimensions
import BCHM.Session5.Relative
import BCHM.Session5.AmpleSums
import BCHM.Session3.FlipOpen
import BCHM.Adjunction
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Transfer generators to the normalization of the punctured ample
model, and lift their common power there. The old sections obtained this
way have no poles except at the omitted component. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
open Session1 Session3 Session4 PencilReturn
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W}
  {U : Puncture D} {C : Crossing D} {S : Side C D.S} {n r : ℕ}

def Away (C : Crossing D) (n : ℕ) (f : X.F) : Prop :=
  ∀ P : Prime X, P ≠ D.A → 0 ≤ (ord P f : ℝ) + (n • C.P) P

namespace SmallModel
variable (R : SmallModel U)
attribute [local instance] hj affine

def source {M : Divisor R.Z} (h : R.Match C.P M) :
    Related C R.F M := by
  refine ⟨R.normal,R.field,R.ord_eq D.S R.F R.floor,fun n f hf y => ?_⟩
  by_cases hz : f = 0
  · exact .inl (by rw [hz,map_zero])
  refine .inr fun Q _ => ?_
  obtain ⟨P,hP⟩ := (D.f.primeOver D.contr.2.1 (Open.prime R.j ⟨_,R.small Q⟩)).exists
  rw [R.ord_eq P Q hP,Finsupp.smul_apply,← h P Q hP]
  simpa only [Finsupp.smul_apply] using ((hf P.val).resolve_left hz) P (specializes_refl _)

theorem away {M : Divisor R.Z} (h : R.Match C.P M) (f : X.F)
    (hf : f ≠ 0) (hs : R.field f ∈ Sections (n • M)) : Away C n f := by
  intro P hp
  obtain ⟨y,hy⟩ : D.f.f P.val ∈ Set.range R.j := by rw [R.range];exact U.contains _ hp
  let L : Prime R.V := ⟨y,by rw [← coheight_eq_of_isOpenImmersion R.j,hy];exact D.small P⟩
  obtain ⟨Q,hQ⟩ := (R.a.primeOver R.normalV L).exists
  have he : D.f.f P.val = R.j (R.a.f Q.val) := by rw [hQ];exact hy.symm
  rw [← R.ord_eq P Q he,Finsupp.smul_apply,h P Q he]
  simpa only [Finsupp.smul_apply] using ((hs Q.val).resolve_left ((map_ne_zero _).mpr hf))
    Q (specializes_refl _)

theorem integral {M : Divisor R.Z} (h : R.Match C.P M) : IntegralDiv M := by
  intro Q
  obtain ⟨P,hP⟩ := (D.f.primeOver D.contr.2.1 (Open.prime R.j ⟨_,R.small Q⟩)).exists
  obtain ⟨a,ha⟩ := primeIntegral D.S P
  have ht := C.divt.2 P
  rw [Finsupp.sub_apply,ha] at ht
  rw [← h _ _ hP]
  exact ⟨a - ord P C.t,by rw [Int.cast_sub]; linarith⟩

theorem inRange {p : ℕ} (hd : InRange p X) : InRange p R.Z := by
  have := finiteTypeStructure W
  have heq : topologicalKrullDim W.S = topologicalKrullDim R.V.S :=
    (topologicalKrullDim_eq_of_isOpen k W.S W.toSpec _ R.j.isOpenEmbedding.isOpen_range
      (Set.range_nonempty R.j)).trans
      R.j.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.symm
  refine ⟨hd.1,?_⟩
  rw [dimensionOfModification R.a,← heq,← dimensionOfModification D.f]
  exact hd.2

theorem ampleWeight [IsAlgClosed k] {M : Divisor R.Z} (h : R.Match C.P M) : Ample R.a.f M := by
  apply ampleOfRelation R.a R.normal R.ample (show (0:ℝ)<1 from zero_lt_one)
  have hq : QPrincipal (R.F.divisor - M) := by
    refine R.tracePrincipal (A := D.S.divisor - C.P) ?_
      ⟨1,C.t,one_pos,by rw [one_smul];exact C.divt⟩
    intro P Q he
    simp only [Finsupp.sub_apply,R.matchedFloor _ _ he,h _ _ he]
  apply (qpRel hq R.a.f).symm.congrDiff
  rw [one_smul]
  abel

theorem cartier {M : Divisor R.Z} (h : IntegralDiv M) (ha : Ample R.a.f M) :
    QCartier M := by
  have hr : RationalDiv M := by
    intro P
    obtain ⟨n,hn⟩ := h P
    exact ⟨n,by simp [hn]⟩
  obtain ⟨n,hn,hc⟩ := Session5.ampleMultiple hr ha
  exact ⟨n,hn,hc.1⟩

include R in
theorem lifted [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hd : InRange p X)
    (hs : S.Valid) (hn : 0 < n) (s : Fin r → S.U.F) (hs' : ∀ i, s i ≠ 0)
    (hsec : ∀ i, S.field (s i) ∈ Sections (n • S.H)) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ f, Away C (n*d) f ∧ RestrictsFunction S.ν.ι f (s i ^ d) := by
  obtain ⟨M,hM⟩ := R.matched C.P
  have ha := R.ampleWeight hM
  have hF := R.cartier (primeIntegral _) R.ample
  have hzero : M R.F = 0 := by rw [← hM _ _ R.floor];exact avoidsAt C.avoids.1 (axes C).1
  obtain ⟨L,G,hg,he⟩ := R.boundary
  obtain ⟨N,_⟩ := reducedPrime R.F
  let ν := N.comparison
  have hl := liftInTwo hp (R.inRange hd) ν hg he
  obtain ⟨H,hH,_⟩ := restrictionExists R.normal ν (R.cartier (R.integral hM) ha) hzero
  let A := R.source hM
  choose t ht using fun i => A.paired ν S (s i)
  have ht' (i) := A.nonzero ν (ht i) (hs' i)
  obtain ⟨d,hd',h⟩ := globalSections hp R.a R.normal R.affine ha ν hl hF hzero hH t ht' hn
    (fun i => sectionOn.mpr (fun y _ => A.transfers ν (ht i) hs hn (hsec i) hH y))
  refine ⟨d,hd',fun i => ?_⟩
  obtain ⟨u,hu,hu'⟩ := h i
  obtain ⟨f,rfl⟩ := A.field.surjective u
  have hf := A.backward ν (A.powers ν (ht i) d) hu'
  have hf0 : f ≠ 0 := by
    intro hz
    rw [hz] at hf
    exact pow_ne_zero _ (hs' i) (restrictUnique hf
      (show RestrictsFunction S.ν.ι 0 0 from ⟨0,map_zero _,map_zero (S.ν.ι.stalkMap _).hom⟩))
  exact ⟨f,R.away hM f hf0 hu,hf⟩

end SmallModel
end BCHM.Comparison.WallChart
end
