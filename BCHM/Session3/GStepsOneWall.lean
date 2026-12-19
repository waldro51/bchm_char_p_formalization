module

public import BCHM.Session4.DirShiftBase
import BCHM.Session4.DirWall

/-!
# A one-prime boundary at a single open wall

This is the one-step argument of Session 4's DirReplaced. The full module
uses directed termination, which itself uses termination over shrinking
opens. Here we need just the one-step calculation.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {s t : Stage U} {v : ℝ} {π : X.S ⟶ U.S}

structure OpenReplacement (s : Stage U) (P : Prime s.X) where
  B : Divisor s.X
  pair : Dlt s.K B
  rel : RelLinEq s.π B s.B
  unit : B P = 1
  unique : UniqueZero s.K B P

theorem next_on_open (w : Wall s t v) (hv : 0 < v) {Q : Prime t.X}
    (hQ : t.B Q = 1) {P : Prime s.X} (he : preceding w Q = P) (D : OpenReplacement s P) :
    ∃ E : OpenReplacement t Q, SameTransform w.a w.b D.B E.B := by
  subst P
  have hx := s.pair.1.2.1.1
  obtain ⟨G,hg,_⟩ := transformUnique hx (wallMark w) D.B
  obtain ⟨M,N,hm,hn,hle⟩ := wall_effective w 0 hv.le hv
  rw [zero_smul,add_zero] at hm hn
  obtain ⟨he',M',N',hm',hn',hle'⟩ :=
    adjust_graph (wallMark w) hx hm hn hle D.rel hg w.boundary
  have hL := t.pair.1.2.1.2.1
  have hG := realCartierOfFactorial t.fac (t.K+G)
  have hzero := unique_over (wallMark w) D.pair.1.2 D.unique hL (wall_canonical w)
    hG hm' hn' hle' (J := overPrime w Q) rfl (overPrime_eq w Q)
  have hsub := compare_lc (wallMark w) D.pair.1.2 hL (wall_canonical w) hG hm' hn' hle'
  have hpos := transform_nonneg (wallMark w) hg D.pair.1.1
  have hpair := dlt_of_unique t.pair hQ ⟨hpos,hsub⟩ hzero
  have hunit : G Q = 1 := (hg _ _ _ rfl (overPrime_eq w Q)).trans D.unit
  exact ⟨⟨G,hpair,he',hunit,hzero⟩,hg⟩

end BCHM.Directed
end
