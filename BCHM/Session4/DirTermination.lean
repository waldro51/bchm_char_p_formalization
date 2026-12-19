module

public import BCHM.Session4.InductionBound
public import BCHM.DirectedSteps
import BCHM.Session4.DirShift
import BCHM.Session4.DirRank
import BCHM.Session4.DirWall
import BCHM.Session4.DirSupport

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

open Filter
open scoped Topology

variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p] (hp : p.Prime)
include alg ch hp

-- @proof dir:wall | 851 | research
/-- At each parameter between zero and the wall the adjoint pullback difference
is effective. Below the wall it is positive over each changing locus. -/
theorem wallComparison {s t : Stage U} {v : ℝ} (w : Wall s t v)
    (hr : InRange p s.X) (x : ℝ) (hx : 0 ≤ x) (hv : x ≤ v) (hpv : 0 < v) :
    ∃ D G, PullsTo w.a (s.D+x • s.C) D ∧ PullsTo w.b (t.D+x • t.C) G ∧ G ≤ D ∧
      ∀ E : Prime w.W, x < v →
        (¬ IsoAt w.f.f (w.f.f (w.a.f E.val)) ∨ ¬ IsoAt w.g.f (w.g.f (w.b.f E.val))) →
        G E < D E := by
  obtain ⟨D,G,L,M,hd,hg,hl,hm,hle,he⟩ := Directed.wall_difference w x hpv
  have hle' : G ≤ D := by
    rw [← sub_nonneg,he]
    exact smul_nonneg (sub_nonneg.mpr ((div_le_one hpv).mpr hv)) (sub_nonneg.mpr hle)
  refine ⟨D,G,hd,hg,hle',fun E hlt hbad => ?_⟩
  have hne : M E ≠ L E := by
    intro h
    obtain ⟨hf,hg⟩ := Directed.iso_of_zero w hl hm hle E h
    exact hbad.elim (fun hn => hn hf) (fun hn => hn hg)
  rw [← sub_pos,← Finsupp.sub_apply,he,Finsupp.smul_apply,smul_eq_mul,Finsupp.sub_apply]
  exact mul_pos (sub_pos.mpr ((div_lt_one hpv).mpr hlt))
    (sub_pos.mpr (lt_of_le_of_ne (hle E) hne))

variable (r : Run U)

-- @proof dir:tail | 850 | hard
/-- An infinite run has a tail on which all steps are flips. -/
theorem smallTail (hr : InRange p (r.s 0).X) : ∀ᶠ i in atTop, Small (r.w i).f := by
  exact Directed.eventually_small r

variable [InductionBound.{u} p] (hr : InScope p (r.s 0).X)
include hr

-- @proof dir:representative | 848 | frontier
/-- The same avoidance holds for a relatively linearly equivalent dlt limiting
boundary retaining the floor and having an ample fractional summand. -/
theorem directedRepresentative (hc : r.Controlled) (u : ℝ) (hu : Tendsto r.u atTop (𝓝 u))
    (B : Divisor (r.s 0).X) (hb : Dlt (r.s 0).K B)
    (he : RelLinEq (r.s 0).π B ((r.s 0).B+u • (r.s 0).C))
    (hf : ∀ P, (r.s 0).B P = 1 → B P = 1)
    (ha : AmpleFraction (r.s 0).π B) : ∀ᶠ i in atTop, (r.w i).Avoids := by
  obtain ⟨v,hv,hle,ht⟩ := Directed.limitExists hp r hr.inRange
  have hev := tendsto_nhds_unique ht hu
  subst v
  exact Directed.avoid_represented hp r hr hc hv hle hu hb he hf ha

-- @proof dir:main | 844 | frontier
/-- For directed scaling with fractional support and dlt limit containing an
ample fractional summand, eventually both changing loci avoid the floor.
In particular a run with every step negative on a unit prime cannot be infinite. -/
theorem directedTermination (hc : r.Controlled) (u : ℝ) (hu : Tendsto r.u atTop (𝓝 u))
    (hd : Dlt (r.s 0).K ((r.s 0).B+u • (r.s 0).C))
    (ha : AmpleFraction (r.s 0).π ((r.s 0).B+u • (r.s 0).C)) :
    (∀ᶠ i in atTop, (r.w i).Avoids) ∧ ¬ (∀ i, (r.w i).FloorNegative) := by
  have he : ∀ D : Divisor (r.s 0).X, RelLinEq (r.s 0).π D D := by
    intro D
    exact ⟨0, 0, 0, fun i => Fin.elim0 i, by simp⟩
  have hev := directedRepresentative hp r hr hc u hu _ hd (he _)
    (Directed.retainedFloor hp r hr.inRange hc u hu hd) ha
  refine ⟨hev, fun hneg => ?_⟩
  obtain ⟨i, hi⟩ := hev.exists
  exact Directed.negativeMeets hp r hr.inRange i (hneg i) hi

end BCHM
end
end
