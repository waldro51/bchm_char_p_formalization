module

public import BCHM.Session2.ResolutionSectorExpansion
public import BCHM.Session2.ResolutionSectorWall
public import BCHM.Session2.WallChartJet
public import BCHM.Session2.WallCoordinates
import BCHM.Session2.WallJoint
import BCHM.Session2.WallFixed
import BCHM.Session2.WallPolar
import BCHM.Session2.WallValues
import BCHM.Session2.ResolutionPencilDenominator
import BCHM.Session2.ComparisonSides
import BCHM.Adjunction
import BCHM.Comparison
import BCHM.Session2.Residues
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Actual generators on the central chart. The old lifts are valid on
any subdivision whose right neighbour has sufficiently large first
coordinate. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}

open WallChart
variable {m : ℕ} {F : Fan m} {T : FanModel F W} {o : Fin m} {q : Modification T.Y X}

structure System (G : Cut C) (J : PencilWeights C) where
  n : ℕ
  pos : 0 < n
  cartier : Cartier (n • G.H)
  bound : ℕ
  generates : ∀ x : G.G.S, ∃ (s : G.G.F) (u : Lift G J n s),
    GeneratesAt G.H n s x ∧ u.r ≤ bound

theorem system [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S) (hr : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties) (G : Cut C) (hg : G.Valid)
    (h : LocalFG B.f.f B.P B.torus) : Nonempty (System G J) := by
  obtain ⟨M,hm⟩ := pencilComparison hp hd hn hr hc B hb G hg
  obtain ⟨l,d,r,f,hl,hl',_,hgen,hf⟩ :=
    PencilReturn.denominator hp hd hn hr hc B hb G hg M hm h
  let hL (i : Fin r) (hi : f i ≠ 0) : Lift G J l (f i) := by
    apply Classical.choice
    obtain ⟨z,t,hz,ht,he⟩ := hf i
    exact lift hb M hi d hz ht he
  let cost (i : Fin r) := if hi : f i ≠ 0 then (hL i hi).r else 0
  refine ⟨⟨l,hl,hl',Finset.univ.sup cost,fun x => ?_⟩⟩
  obtain ⟨i,hi⟩ := hgen x
  refine ⟨f i,hL i hi.1,hi,?_⟩
  simpa only [cost,dite_eq_left hi.1] using
    (Finset.le_sup (s := Finset.univ) (f := cost) (Finset.mem_univ i))

theorem Lift.inView {n : ℕ} {s : G.G.F} (u : Lift G J n s) (a : InitialMap C T q)
    (ho : F.v o.castSucc = (J.a,J.b)) (hr : u.r ≤ (F.v o.succ).1)
    {V : View T o Y} (A : Polar V C)
    {Z : Variety k} {L : Joint C T q o} {ν : Normalization (T.E o.castSucc) Z}
    (R : Joint.Coordinates G L ν) :
    V.move D u.f ∈ Sections (n • A.P) ∧ RestrictsFunction ν.ι (q.pull u.f) (R.ι s) := by
  have ht := a.firstValue o.castSucc
  have hu := a.secondValue o.castSucc
  rw [ho] at ht hu
  have hc := centre a.normal (a.specializes o.castSucc) u.expansion ht hu ν
  have he : RestrictsFunction ν.ι (q.pull u.f) (R.ι s) := by
    simpa only [← map_add,sub_add_cancel,zero_add] using restrictAdd hc (R.res u.residue)
  refine ⟨fun y => .inr fun P _ => ?_,he⟩
  by_cases hE : V.E = P
  · subst P
    rw [V.leftValue a,Finsupp.smul_apply,(A.avoids a).1,smul_zero,add_zero]
    apply Int.cast_nonneg
    have := primeDVR a.normal (T.E o.castSucc)
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp
    rw [← ν.generic]
    obtain ⟨z,hz,_⟩ := he
    exact ⟨z,hz⟩
  by_cases hN : V.N = P
  · subst P
    rw [V.rightValue a,Finsupp.smul_apply,(A.avoids a).2.2.1,smul_zero,add_zero]
    have hd := F.regular o
    rw [ho] at hd
    obtain ⟨b,hb⟩ := near a.normal (a.specializes o.succ) u.expansion
      (a.firstValue o.succ) (a.secondValue o.succ) hd hr
    obtain ⟨c,hc⟩ := pullRegular (C := C) u.v (by obtain ⟨w,hw,_⟩ := u.residue;exact ⟨w,hw⟩)
      (a.specializes o.succ)
    have := primeDVR a.normal (T.E o.succ)
    apply Int.cast_nonneg
    exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp
      ⟨b+c,by rw [map_add,hb,hc,← map_add,sub_add_cancel]⟩
  obtain ⟨P',hs,ha,hv⟩ := V.oldValue a P hE hN
  rw [hv,Finsupp.smul_apply,(A.old a hE hN hs ha hv).1]
  simpa only [Finsupp.smul_apply] using u.away P' hs ha

theorem centralChart [IsAlgClosed k] (hc : Retained C) (hg : G.Valid)
    (H : System G J) (a : InitialMap C T q)
    (ho : F.v o.castSucc = (J.a,J.b)) (hr : H.bound ≤ (F.v o.succ).1)
    (V : View T o Y) : FinitelyGeneratedOver (X := Y) (U := Y) (𝟙 Y.S) V.E.divisor := by
  have hi : 0 < o.val := by
    by_contra! h
    have he : o.castSucc = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
    have hb : 0 < J.b := Nat.div_pos (Nat.le_of_dvd J.pos.1 (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ J.pos.1)
    rw [he,F.first] at ho
    exact hb.ne (congrArg Prod.snd ho)
  obtain ⟨z,hz,h₁,h₂⟩ := adjacent a o
  let L : Joint C T q o := ⟨a,hi,z,hz,h₁,h₂⟩
  obtain ⟨N,_⟩ := reducedPrime (T.E o.castSucc)
  obtain ⟨R⟩ := Joint.coordinates hg L N.comparison
  obtain ⟨A⟩ := polar V C
  have hs : 0 ≤ slope D.ρ (F.v o.castSucc) := by rw [ho,centre_slope]
  obtain ⟨π,hp,he,hπ⟩ := R.projectionAt hc hg hs (allPowers hc G hg) A
  apply generatedWall (R.boxAt hc hg (next_slope ho) A hp he hπ) H.n
  refine ⟨H.pos,R.openCartier H.cartier,fun x => ?_⟩
  obtain ⟨s,u,hs',hu⟩ := H.generates (R.U.π (R.j x))
  obtain ⟨hf,hres⟩ := u.inView a ho (hu.trans hr) A R
  exact ⟨_,hf,_,hπ _ _ hres,R.liftGenerator hs'⟩

end BCHM.Comparison.Sector
end
