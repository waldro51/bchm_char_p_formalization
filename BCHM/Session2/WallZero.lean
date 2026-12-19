module

public import BCHM.Types.Induction
public import BCHM.Session2.WallFamily
public import BCHM.Session2.WallOpposite
import BCHM.Session2.WallUpper
import BCHM.Session2.WallValues
import BCHM.Session2.InitialForm
import BCHM.Session2.ResolutionStalk

/-! In slope zero it suffices to use actual sections on the first wall.
The pole bound is independent of all subsequent subdivisions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {S : Side C D.S} {G : Cut C} {m : ℕ} {F : Fan m} {i : Fin m}
  {R : FanModel F W} {B : View R i Y} {q : Modification R.Y X}

theorem returned (A : Polar B C) (a : InitialMap C R q) (hi : i.val = 0)
    (H : Family S) (h : H.bound ≤ (F.v i.succ).1) (l : Fin H.r) :
    B.move D (H.f l) ∈ Sections (H.n • A.P) := by
  have h₀ : i.castSucc = 0 := Fin.ext hi
  have h₁ : (F.v i.succ).2 = 1 := by
    have he := F.regular i
    rw [h₀,F.first] at he
    simpa [det] using he
  refine fun y => .inr fun L _ => ?_
  by_cases he : B.E = L
  · subst L
    rw [B.leftValue a,h₀,ord,
      Resolution.ord_pull q D.dlt.1.2.1.1 _ (by rw [a.zero,D.S.property]),a.zero]
    simpa only [Finsupp.smul_apply,(A.avoids a).1,avoidsAt C.avoids.1 (axes C).1,ord]
      using H.away l D.S D.distinct
  by_cases hn : B.N = L
  · subst L
    rw [B.rightValue a,Finsupp.smul_apply,(A.avoids a).2.2.1,smul_zero,add_zero]
    exact_mod_cast clearPole (H.away l) (H.res l) (H.localImage l) (H.cost l) q a.normal
      (R.E i.succ) (a.specializes i.succ)
      (by rw [a.firstValue];exact_mod_cast h) (by rw [a.secondValue,h₁];rfl)
  obtain ⟨P,hs,ha,hp⟩ := B.oldValue a L he hn
  rw [hp,Finsupp.smul_apply,(A.old a he hn hs ha hp).1]
  simpa only [Finsupp.smul_apply] using H.away l P ha

theorem zeroChart [IsAlgClosed k] (pos : 0 ≤ D.ρ) (M : Marked S G) (H : Family S)
    (hi : i.val = 0) (h : H.bound ≤ (F.v i.succ).1)
    (a : InitialMap C R q) (B : View R i Y) :
    FinitelyGeneratedOver (X := Y) (U := Y) (𝟙 Y.S) B.E.divisor := by
  obtain ⟨A⟩ := polar B C
  obtain ⟨π,hp,he,hf,hr⟩ := projection A a hi M
  let T := initialBase A a hi pos M π hp he hf hr
  apply generatedWall T H.n
  refine ⟨H.hn,H.cartier,fun y => ?_⟩
  obtain ⟨l,hl⟩ := H.gen y
  exact ⟨_,returned A a hi H h l,_,(hr _ _).mp (H.res l),hl⟩

theorem zeroSlope [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1)) (hd : InRange p X)
    (hn : 3 ≤ topologicalKrullDim X.S) (hr : RankOne D.f.f) (C : Crossing D)
    (h : D.ρ = 0) (off : OffSecond D) :
    ∃ N : ℕ, ∀ (m : ℕ) (F : Fan m) (i : Fin m), i.val = 0 → N ≤ (F.v i.succ).1 →
      ∀ R : FanModel F W, Starts C R → ∀ A : WallMap R i,
        FinitelyGeneratedOver A.g.f (R.E i.castSucc).divisor := by
  have hc := retainedCrossing hp hd hn C h.ge
  obtain ⟨S,G,⟨M⟩⟩ := marking hp dim prior hd hn hc
  obtain ⟨H⟩ := family hp hd h off M.valid
  refine ⟨H.bound,fun m F i hi hv R h' A => firstChart hr h.ge hc hi h' A ?_⟩
  obtain ⟨q,a⟩ := initialMap h'
  exact fun _ B => zeroChart h.ge M H hi hv a B

end BCHM.Comparison.WallChart
end
