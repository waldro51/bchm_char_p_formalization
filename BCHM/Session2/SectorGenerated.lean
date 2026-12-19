module

public import BCHM.Types.Induction
public import BCHM.Session2.SectorGeneratedComparison
import BCHM.Session2.AxisNear
import BCHM.Session2.AxisShift
import BCHM.Session2.AxisSource
import BCHM.Session2.WallOverlap
import BCHM.Session2.WallUpper
import BCHM.Session2.WallSideWitness
import BCHM.Session2.WallCurrentCurve
import BCHM.Session2.WallRecords
import BCHM.Session2.WallValues
import BCHM.Session2.ComparisonSides
import BCHM.Adjunction
import BCHM.Comparison

/-! The common functions generate on the union of all the axes
from the interior starting ray up to, but excluding, the final ray. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallChart Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y Z : Variety k} {D : TwoFloors X W}
  {m n : ℕ} {F : Fan m} {C : Crossing D} {R U : FanModel F W} {q : Modification R.Y X}
  {L : Divisor U.Y} {G : Cut C} {S : Side C D.S} {w i : Fin m}


open Axis
variable {p : ℕ} [CharP k p]

theorem complete (hp : p.Prime) (hd : InRange p X)
    (hc : Retained C) (hg : G.Valid) (hn : 0 < n) (A : Source S G n)
    (s : Status D U w (Fin.last m)) (ho : WallStart.Origin D U s.K s.B)
    (hR : Starts C R) (tr : Tracks R U)
    (ha : ∀ i : Fin m, w.succ ≤ i.castSucc → ∃ N : ℕ, ∀ n ≥ N,
      Ample U.f.f (C.h • Sector.polar F w U.E i + n • adjusted F w U.E (Fin.last m))) :
    GeneratedOn U.total (⋃ i : Fin m, ⋃ (_ : w.succ ≤ i.castSucc), (U.E i.castSucc).locus) := by
  have hy := s.dlt.1.2.1.1
  obtain ⟨q,a⟩ := initialMap hR
  obtain ⟨L,hl⟩ := oldFrame C U
  let d := m - w.succ.val
  let j : Fin d → Fin m := fun t =>
    ⟨w.succ.val + t.val,by have ht := t.isLt; unfold d at ht; omega⟩
  have hstart (t : Fin d) : w.succ ≤ (j t).castSucc := Nat.le_add_right _ _
  let E (t : Fin d) := U.E (j t).castSucc
  let b (r : Fin A.r) := image U D (A.f r)
  have hq := WallPair.index hl
  have hz (t : Fin d) : L (E t) = 0 := hl.zero a tr _
  have haxis (t : Fin d) (x : U.Y.S) (he : (E t).val ⤳ x) : PencilReturn.At (E t) L b n x := by
    obtain ⟨N,_⟩ := reducedPrime (U.E (j t).castSucc)
    exact liftAxis hp hd s.toFrame N.comparison (hz t) A
      (eachAxis s (hstart t) hc hg A a tr hl (ha _ (hstart t)) N.comparison) x he
  have hs (u v : Fin d) (huv : u.val + 1 = v.val) (r : Fin A.r) :
      Agrees (E u) (E v) L (b r) := by
    have he : (j v).castSucc = (j u).succ := Fin.ext (by simp [j]; omega)
    unfold E
    rw [he]
    intro y hi hj hm
    have hc' := overlapCodim U hy s.dlt.1.2.1.2.1 (j u) hi hj hm
    have hsp : D.f.f C.x ⤳ U.f.f y := by
      have hpos : 0 < (j u).val := (Nat.zero_lt_succ w.val).trans_le (hstart u)
      have hin := a.interior (j u).castSucc (Fin.ne_of_val_ne hpos.ne')
        (Fin.castSucc_lt_last _).ne
      rw [← hin,← Scheme.Hom.comp_apply,a.comm,(tr.basis _).center]
      exact hi.map U.f.f.continuous
    have he' := centerOfOverlapFrame hp hc U s.toFrame ho (j u) hc' hi hj hsp
    exact regularity hc hy a tr hl he' (A.reg r)
  let Z := ⋃ i : Fin m, ⋃ (_ : w.succ ≤ i.castSucc), (U.E i.castSucc).locus
  have hclosed : IsClosed Z :=
    isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hcov (x : U.Y.S) (hx : x ∈ Z) : ∃ u, (E u).val ⤳ x := by
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
    have hle : w.succ.val ≤ i.val := hi
    let u : Fin d := ⟨i.val - w.succ.val,by unfold d; omega⟩
    have he : j u = i := Fin.ext (Nat.add_sub_of_le hle)
    refine ⟨u,?_⟩
    unfold E
    rw [he]
    exact specializes_iff_mem_closure.mpr hx
  have hap (u v : Fin d) (h : u.val + 1 < v.val) : Disjoint (E u).locus (E v).locus :=
    U.apart (j u).castSucc (j v).castSucc (by simp [j]; omega)
  apply shift (D := L) (t := image U D C.t) hl
  refine unionGeneration (b := b) hy hq hn hz hclosed hcov ?_
  exact fun x hx => gather hp hy hq hap hz hs (fun i => haxis i x) (hcov x hx)

theorem generated (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1)) (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (_hr : RankOne D.f.f) (hc : Retained C)
    (s : Status D U w (Fin.last m)) (ho : WallStart.Origin D U s.K s.B)
    (hR : Starts C R) (tr : Tracks R U)
    (ha : ∀ i : Fin m, w.succ ≤ i.castSucc → ∃ N : ℕ, ∀ n ≥ N,
      Ample U.f.f (C.h • Sector.polar F w U.E i + n • adjusted F w U.E (Fin.last m))) :
    GeneratedOn U.total (⋃ i : Fin m, ⋃ (_ : w.succ ≤ i.castSucc), (U.E i.castSucc).locus) := by
  obtain ⟨S,T,E,B,h,hs,ht'⟩ := pltTargets hp dim prior hd hn C hc
  obtain ⟨G,hG,_,hg⟩ := identifyCuts hc S T E B h hs ht'
  obtain ⟨n,hn',hS,_⟩ := sourceWeight G S T hg h.1 h.2.1
  obtain ⟨A,_,_⟩ := markedSide hc hg h.1 hG
  obtain ⟨J⟩ := source A hS
  exact complete hp hd hc hg hn' J s ho hR tr ha

end BCHM.Comparison.Sector
end
