module

public import BCHM.Types.Induction
public import BCHM.Session2.WallFirstJet
public import BCHM.Session2.ComparisonSides
import BCHM.Session2.ResolutionPencilNormalization
import BCHM.Session2.ResolutionWall
import BCHM.Session2.WallStart
import BCHM.Session2.WallAffine
import BCHM.Session2.WallMatch
import BCHM.Session2.WallView

/-! First wall generation in the case of positive slope. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {p : ℕ} [CharP k p] {m : ℕ} {F : Fan m} {i : Fin m}
  {R : FanModel F W}

theorem marking (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1)) (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (hc : Retained C) : ∃ (S : Side C D.S) (G : Cut C), Nonempty (Marked S G) := by
  obtain ⟨S,U,E,F,h,hs,hu⟩ := pltTargets hp dim prior hd hn C hc
  obtain ⟨G,⟨E',ν,_,ho,_,_,_,_,hh⟩,_,_⟩ := identifyCuts hc S U E F h hs hu
  have he : E = E' := by
    obtain ⟨s,hs',h1⟩ := h.2.2.1
    obtain ⟨s',hs'',h2⟩ := ho
    rw [restrictUnique hs' hs''] at h1
    have hz := (h1.2 E).trans (h2.2 E).symm
    by_contra hne
    simp [Prime.divisor,Ne.symm hne] at hz
  exact ⟨S,G,⟨⟨h.1,E',ν,ho,by rw [← he];exact hs.2.1,hh⟩⟩⟩

theorem selfTracks (R : FanModel F W) : Tracks R R := by
  have h (P : Prime R.Y) : Match R R P P := ⟨fun _ => Iff.rfl,fun _ => rfl,rfl⟩
  exact ⟨fun P => ⟨P,h P⟩,fun P => ⟨P,h P⟩⟩

theorem positiveChart (hp : p.Prime) (pos : 0 < D.ρ) {S : Side C D.S} {G : Cut C}
    (M : Marked S G)
    (hl : ∀ (x : X.S), D.S.val ⤳ x → Order.coheight x = 2 → ∀ b : S.U.F,
      (∀ Q : Prime S.U, S.ν.ι Q.val = x → 0 ≤ ord Q b) → b ∈ LocalImage S.ν 0 x)
    {n : ℕ} (hn : 0 < n) (hc : Cartier (n • C.P)) (hg : CommonSections S.H n)
    (hi : i.val = 0) (hv : n*C.h ≤ (F.v i.succ).1) {q : Modification R.Y X}
    (a : InitialMap C R q) (B : View R i Y) :
    FinitelyGeneratedOver (X := Y) (U := Y) (𝟙 Y.S) B.E.divisor := by
  obtain ⟨A⟩ := polar B C
  obtain ⟨H,hE,hd,he,hj⟩ := firstJet A a hi pos.le M hl hn hc hg
  obtain ⟨l,h⟩ := actualFromJets hp H n 1 hj
    (by rw [one_mul,he,hd]; exact hv.trans (weightBound C pos _))
  rw [← hE]
  exact generatedWall H _ (h l le_rfl)

theorem firstChart (hr : RankOne D.f.f) (pos : 0 ≤ D.ρ) (hc : Retained C)
    (hi : i.val = 0) (h : Starts C R) (A : WallMap R i)
    (fg : ∀ (Y : Variety k) (B : View R i Y),
      FinitelyGeneratedOver (X := Y) (U := Y) (𝟙 Y.S) B.E.divisor) :
    FinitelyGeneratedOver A.g.f (R.E i.castSucc).divisor := by
  have := D.affine
  obtain ⟨s⟩ := WallStart.initialState hr pos hc R h
  have hs : IsNormal R.Y.S := s.dlt.1.2.1.1
  have hs' : Nonempty (WallStart.State D R i.castSucc) := by
    rw [show i.castSucc = 0 from Fin.ext hi];exact ⟨s⟩
  obtain ⟨s'⟩ := hs'
  obtain ⟨Y,j,B,hj,_,hj',he,_⟩ := view A hs (selfTracks R)
  exact WallGeneration.overExceptional A.g hs A.proper.2.1.2.1 A.proper.1 _
    (R.fac _ (primeIntegral _)) j B.normal (fun y hy => by
      rw [hj']; exact covers A s' pos y hy) _ he (fg Y B)

theorem opposite (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1)) (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (hr : RankOne D.f.f) (C : Crossing D) (pos : 0 < D.ρ) :
    ∃ N : ℕ, ∀ (m : ℕ) (F : Fan m) (i : Fin m), i.val = 0 → N ≤ (F.v i.succ).1 →
      ∀ R : FanModel F W, Starts C R → ∀ A : WallMap R i,
        FinitelyGeneratedOver A.g.f (R.E i.castSucc).divisor := by
  have hc := retainedCrossing hp hd hn C pos.le
  obtain ⟨S,G,⟨M⟩⟩ := marking hp dim prior hd hn hc
  obtain ⟨n,hn,hc',hg⟩ := initialWeight C M.valid
  have hl := PencilReturn.liftInTwo hp hd S.ν D.dlt
    (by simp [Prime.divisor,D.distinct.symm,D.floor.2.1])
  refine ⟨n*C.h,fun m F i hi hv R h A => firstChart hr pos.le hc hi h A ?_⟩
  obtain ⟨q,a⟩ := initialMap h
  exact fun _ B => positiveChart hp pos M hl hn hc' hg hi hv a B

end BCHM.Comparison.WallChart
end
