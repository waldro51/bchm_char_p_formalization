module

public import BCHM.Types.Induction
public import BCHM.Session2.SectorContract
public import BCHM.Session2.ResolutionSectorCentral
public import BCHM.Session2.ResolutionSectorSubdivision
import BCHM.Session2.ResolutionSectorWall
import BCHM.Session2.ResolutionFanStarts
import BCHM.Session2.WallMatch
import BCHM.Session2.WallValues
import BCHM.Session3.GStepsNext
import BCHM.Session4.ExPullback
import BCHM.Session1.Linear

/-! Run the central wall and all walls to its right. The untouched end
of the fan remains available as a projective compactification. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallStart WallChart Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {D : TwoFloors X W} {C : Crossing D} {G : Cut C} {J : PencilWeights C}
  {m : ℕ} {F : Fan m} {i w : Fin m} {T R U : FanModel F W}
  {p : ℕ} [CharP k p]

theorem step (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1)) (range : InRange p X)
    (hc : Retained C) (hg : G.Valid) (st : Status D T w i.castSucc)
    (hR : Starts C R) (tr : Tracks R T) (ho : Origin D T st.K st.B)
    (A : Datum T i) (he : A.H = Sector.polar F w T.E i)
    (h : FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor)
    (hf : WallPair.AdjacentFibres A) :
    ∃ (U : FanModel F W) (s : Status D U w i.succ),
      Origin D U s.K s.B ∧ Tracks R U ∧
      ∃ u : ℝ, 0 < u ∧ Ample U.f.f (U.total + u • Sector.polar F w U.E i) := by
  obtain ⟨U,s,hs,ht,⟨B⟩⟩ := pass hp dim prior range hc hg st hR tr ho A he h hf
  have hm := transport T U w i A.g B.h A.proper.2.1.2.1 st.dlt.1.2.1.1 B.target B.small
    (ampleReal A.wallClass.1) (he ▸ A.wallClass.2) B.same
  have hproj : ProjectiveOver (B.h.f ≫ A.v.f) := B.comm.symm ▸ U.f.projective
  obtain ⟨u,hu,ha⟩ := Graphs.composite_ample B.target A.proper.2.1.2.1 hproj B.ample
    A.wallClass.1 (Session4.restrictsOfPull B.h A.proper.2.1.2.1 B.target
      (ampleReal A.wallClass.1) hm) (realCartierOfFactorial U.fac _)
  rw [B.comm] at ha
  exact ⟨U,s,hs,ht,u,hu,ha⟩

theorem run (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1)) (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (hr : RankOne D.f.f) (hc : Retained C) (B : Pencil J) (hb : B.Properties)
    (h : LocalFG B.f.f B.P B.torus) :
    ∃ (m : ℕ) (F : Fan m) (o w v : Fin m) (R U : FanModel F W)
      (s : Status D U w (Fin.last m)),
      w.succ = o.castSucc ∧ F.v o.castSucc = (J.a,J.b) ∧ v.succ = Fin.last m ∧
      Starts C R ∧ Tracks R U ∧ Origin D U s.K s.B ∧
      ∃ u : ℝ, 0 < u ∧ Ample U.f.f (U.total + u • Sector.polar F w U.E v) := by
  obtain ⟨N,hN⟩ := central hp dim prior hd hn hr hc B hb h
  obtain ⟨G,hG⟩ := (twoFloorComparison hp dim prior hd hn C).2.1 hc
  obtain ⟨S,V,hS,hV,h₁,h₂⟩ := hG.2.2.2.2.2.2
  obtain ⟨b,hb',hbS,hbV⟩ := sourceWeight G S V hG hS hV
  obtain ⟨m,F,o,w,hw,ho,hs,ht,hbnd⟩ := subdivision J N b
  obtain ⟨Y,a,E,K,L,hfac,hinj,hsep,h0,hLast,hCent,h₃,h₄,hK,hB,hZ,hdlt,hpull⟩ :=
    realizeFan C F
  obtain ⟨R,hR⟩ := FanBase.starts hp C F a E K L hfac hinj hsep h0 hLast hCent
    h₃ h₄ hK hB hZ hdlt hpull
  have z : Center F w D.ρ := ⟨hw.symm ▸ Fin.castSucc_lt_last o,by rw [hw,ho,centre_slope J]⟩
  have hi : ∀ i : Fin m, o ≤ i → ∃ (U : FanModel F W) (s : Status D U w i.succ),
      Origin D U s.K s.B ∧ Tracks R U ∧
      ∃ u : ℝ, 0 < u ∧ Ample U.f.f (U.total + u • Sector.polar F w U.E i) := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro hle
      rcases hle.eq_or_lt with he|hl
      · rw [← he]
        have hst : ∃ t : Status D R w o.castSucc, Origin D R t.K t.B := by
          rw [← hw]
          exact start hr hc hR z
        obtain ⟨s,hs'⟩ := hst
        obtain ⟨A,hA⟩ := contract hp dim prior hd s
        have ha' : PullsTo A.g A.M (wall F R.E o) :=
          (hA.trans (center_polar R.E hw)) ▸ A.wallClass.2
        let A' : WallMap R o := ⟨A.V,A.g,A.v,A.M,A.comm,A.proper,⟨A.wallClass.1,ha'⟩,A.negative⟩
        obtain ⟨q,aq⟩ := initialMap hR
        obtain ⟨hfg,hfib⟩ := hN m F o w hw ho hs ht R aq A'
        have htr : Tracks R R := by
          have eq (P : Prime R.Y) : Match R R P P := ⟨fun _ => Iff.rfl,fun _ => rfl,rfl⟩
          exact ⟨fun P => ⟨P,eq P⟩,fun P => ⟨P,eq P⟩⟩
        exact step hp dim prior hd hc hG s hR htr hs' (datum A') (center_polar R.E hw).symm hfg hfib
      let j : Fin m := ⟨i.val-1,by omega⟩
      have hj : o ≤ j := by change o.val ≤ i.val-1;omega
      have hji : j < i := by change i.val-1 < i.val;omega
      have heq : j.succ = i.castSucc := Fin.ext (by simp [j];omega)
      have hprev := ih j hji hj
      rw [heq] at hprev
      obtain ⟨T,s,hst,tr,_⟩ := hprev
      obtain ⟨A,hA⟩ := contract hp dim prior hd s
      have hpos : w.succ < i.castSucc := by rw [hw];exact Fin.castSucc_lt_castSucc_iff.mpr hl
      obtain ⟨hfg,hfib⟩ := laterFG hp hc hG S V h₁ h₂ hS hV b hb' hbS hbV s hpos hR tr A hA (hbnd _ hl)
      exact step hp dim prior hd hc hG s hR tr hst A hA hfg hfib
  let v : Fin m := ⟨m-1,by have := F.size;omega⟩
  have hv : v.succ = Fin.last m := Fin.ext (by simp [v];have := F.size;omega)
  have hv' : o ≤ v := by change o.val ≤ m-1; omega
  have hh := hi v hv'
  rw [hv] at hh
  obtain ⟨U,s,ho',tr,ha'⟩ := hh
  exact ⟨m,F,o,w,v,R,U,s,hw,ho,hv,hR,tr,ho',ha'⟩

end BCHM.Comparison.Sector
end
