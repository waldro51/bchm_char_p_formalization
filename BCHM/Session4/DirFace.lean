module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.DirFaceShift
public import BCHM.Session4.DirTermination
import BCHM.Session4.DirAmple
import BCHM.Session4.DirRepresentative
import BCHM.Session4.DirSNC
import BCHM.Session4.DirShiftBase
import BCHM.Session4.Mobile
import BCHM.Session5.Relative
import BCHM.Dilution
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Correct the scaled walls by the same multiple of the weight throughout
the program, retaining the original floor and an ample fractional summand. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.BPF
namespace Face
open Session1 Session4 _root_.BCHM.Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k}
  {S T : FaceModel U} {u c : ℝ} {p : ℕ} [InductionBound.{u} p] [CharP k p]

set_option maxHeartbeats 1000000 in
theorem start (hp : p.Prime) (hu : 0 < u) (hc : 0 < c)
    (ha : Ample S.s.π S.s.C)
    (hf : ∃ d : ℝ, 0 < d ∧ d • S.s.C ≤ Fraction S.s.B)
    (h : Dlt S.s.K (S.s.B+u • S.s.C)) :
    ∃ (A : Shifted S c) (ε : ℝ), 0 < ε ∧ ∀ v ∈ Set.Icc 0 u,
      Dlt S.s.K (A.F+v • S.s.C) ∧ ε • S.s.C ≤ Fraction (A.F+v • S.s.C) := by
  obtain ⟨d,hd,hh⟩ := hf
  let ε := d/2
  have hε : 0 < ε := half_pos hd
  have hC := S.scaling.2
  have hB : d • S.s.C ≤ S.s.B := hh.trans (fraction_le S.s.pair.1.1)
  have hkeep : ε • S.s.C ≤ S.s.B - ε • S.s.C := by
    apply le_sub_iff_add_le.mpr
    rw [← add_smul,show ε+ε = d from add_halves d]
    exact hB
  have hA : Ample S.s.π (ε • S.s.C + c • S.M) := by
    have hh := ampleScale ((nef S).2 _ (ampleScale ha hε) c⁻¹ (inv_pos.mpr hc)) hc
    rw [smul_add,smul_inv_smul₀ hc.ne',add_comm] at hh
    exact hh
  obtain ⟨G,hG,hrel,_,_,hpert⟩ := Dilution.dltPerturbation hp _ S.s.proj _ _ _ h
    (semiample_of_ample (normal S) _ hA) 1 one_pos
  obtain ⟨hD,_,_⟩ := hpert 1 zero_le_one (by simp)
  rw [one_smul] at hD
  let F := S.s.B - ε • S.s.C + G
  have hF : ε • S.s.C ≤ F := hkeep.trans (le_add_of_nonneg_right hG)
  have hh' (v : ℝ) (hv : v ∈ Set.Icc 0 u) :
      Dlt S.s.K (F+v • S.s.C) ∧ ε • S.s.C ≤ Fraction (F+v • S.s.C) := by
    have hsc := smul_nonneg hv.1 hC
    have hle := hF.trans (le_add_of_nonneg_right hsc)
    have hbd : F+v • S.s.C + ε • S.s.C ≤ S.s.B+u • S.s.C+G := by
      rw [show F+v • S.s.C + ε • S.s.C = S.s.B+v • S.s.C + G by unfold F; abel]
      exact add_le_add_left (add_le_add_right (smul_le_smul_of_nonneg_right hv.2 hC) _) _
    have he := smul_nonneg hε.le hC
    refine ⟨dlt_lower hD (realCartierOfFactorial S.s.fac _) (he.trans hle)
      ((le_add_of_nonneg_right he).trans hbd),fun P => ?_⟩
    by_cases hP : (F+v • S.s.C) P = 1
    · have hhP := (hbd P).trans (hD.1.2.bound P)
      rw [Finsupp.add_apply,hP] at hhP
      rw [Fraction,Finsupp.filter_apply,ite_eq_right (not_not.mpr hP)]
      linarith
    rw [Fraction,Finsupp.filter_apply,ite_eq_left hP]
    exact hle P
  have hf0 := (hh' 0 ⟨le_rfl,hu.le⟩).1
  rw [zero_smul,add_zero] at hf0
  have hlin : RelLinEq S.s.π F (S.s.B+c • S.M) := hrel.congrDiff (by unfold F; abel)
  refine ⟨⟨F,hf0,hlin,fun P hP => ?_⟩,ε,hε,hh'⟩
  have hzero : S.s.C P = 0 := by
    have hhP := hh P
    simp [Fraction,hP] at hhP
    exact le_antisymm (nonpos_of_mul_nonpos_right hhP hd) (hC P)
  apply le_antisymm (hf0.1.2.bound P)
  simp only [F,Finsupp.add_apply,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,hzero,
    hP,mul_zero,sub_zero]
  exact le_add_of_nonneg_right (hG P)

theorem impossible (w : FaceStep S T u) (A : Shifted S c) (B : Shifted T c)
    (h : SameTransform w.a w.b A.F B.F)
    (hn : Nef S.s.π (S.s.D+u • S.s.C+c • S.M))
    (hs : Small w.f) (hav : (shiftedWall w A B h hn).Avoids) : False := by
  have hr : RankOne w.g.f := (w.type.resolve_right (fun h => h.1 hs)).2
  obtain ⟨D,hD,hneg,_⟩ := hr
  apply hneg
  rw [NumEq,sub_zero]
  refine ⟨hD,fun C hv => ?_⟩
  obtain ⟨x,y,hxy⟩ := C.nonconstant
  obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp ((flippedFloor w C hv).2 (Set.mem_range_self x))
  have hi : IsoAt w.g.f (w.g.f (C.f x)) :=
    hav.2 _ (Set.mem_iUnion₂.mpr ⟨P,B.keep P hP,hx⟩)
  exact (hxy (iso_injective w.g hi (hv y x))).elim

set_option maxHeartbeats 1000000 in
theorem terminate (hp : p.Prime) (s : ℕ → FaceModel U) (hd : InScope p (s 0).s.X)
    (u : ℕ → ℝ) (hm : Antitone u) (hpos : ∀ i, 0 < u i)
    (w : ∀ i, FaceStep (s i) (s (i+1)) (u i))
    (ha : Ample (s 0).s.π (s 0).s.C)
    (a : Shifted (s 0) c) {ε : ℝ} (hε : 0 < ε)
    (hb : ∀ v ∈ Set.Icc 0 (u 0), Dlt (s 0).s.K (a.F+v • (s 0).s.C) ∧
      ε • (s 0).s.C ≤ Fraction (a.F+v • (s 0).s.C))
    (hn : ∀ i, Nef (s i).s.π ((s i).s.D+u i • (s i).s.C+c • (s i).M)) : False := by
  have hstep (i : ℕ) (A : Shifted (s i) c) := advance (w i) (hpos i) A
  choose next hnext using hstep
  let A : (i : ℕ) → Shifted (s i) c := Nat.rec a next
  let r : Run U := ⟨fun i => (A i).stage,u,hpos,hm,fun i =>
    shiftedWall (w i) (A i) (A (i+1)) (hnext i (A i)) (hn i)⟩
  have hr : InScope p (r.s 0).X := hd
  obtain ⟨v,hv,hle,ht⟩ := limitExists hp r hr.inRange
  have h0 := (hb 0 ⟨le_rfl,(hpos _).le⟩).2
  rw [zero_smul,add_zero] at h0
  have hctl : r.Controlled := ⟨(s 0).scaling.2,ε,hε,h0⟩
  obtain ⟨hpv,hfv⟩ := hb v ⟨hv,hle 0⟩
  have hamp : AmpleFraction (r.s 0).π ((r.s 0).B+v • (r.s 0).C) :=
    ⟨ε • (s 0).s.C,smul_nonneg hε.le (s 0).scaling.2,ampleScale ha hε,hfv⟩
  obtain ⟨i,hi,hav⟩ :=
    ((smallTail hp r hr.inRange).and (directedTermination hp r hr hctl v ht hpv hamp).1).exists
  exact impossible (w i) (A i) (A (i+1)) (hnext i (A i)) (hn i) hi hav

end Face
variable {k : Type u} [Field k] {U : Variety k}

-- @supports bpf:face
-- @proof bpf:faceTermination | 9576 | research
/-- An infinite sequence of negative steps on the zero face with controlled
scaling is impossible. The scaled wall divisors need only be nef on that
face, and each step preserves the semiample weight on the floor. -/
theorem faceTermination [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (s : ℕ → FaceModel U) (hd : InScope p (s 0).s.X)
    (u : ℕ → ℝ) (hm : Antitone u) (hpos : ∀ i, 0 < u i)
    (ha : Ample (s 0).s.π (s 0).s.C)
    (hc : ∃ δ : ℝ, 0 < δ ∧ δ • (s 0).s.C ≤ Fraction (s 0).s.B)
    (hdlt : Dlt (s 0).s.K ((s 0).s.B + u 0 • (s 0).s.C))
    (w : ∀ i, FaceStep (s i) (s (i+1)) (u i)) : False := by
  obtain ⟨c,hc',hn⟩ := Face.uniform_nef hp s hd u hm hpos hdlt.1 w
  obtain ⟨A,ε,hε,hb⟩ := Face.start (S := s 0) hp (hpos 0) hc' ha hc hdlt
  exact Face.terminate hp s hd u hm hpos w ha A hε hb hn

end BCHM.BPF
end
