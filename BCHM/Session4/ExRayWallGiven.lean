module

public import BCHM.Session4.InductionBound
public import BCHM.Types.Directed
public import BCHM.Types.Graphs
import BCHM.Session4.ExFloorWall
import BCHM.Session4.ExThresholdCore
import BCHM.Session4.ExRationalLC
import BCHM.Session1.ProjectiveAmple
import BCHM.Session5.DescendTwists
import BCHM.Session5.Rational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}

/-- The prime-floor flip input, expressed on a marked dlt stage. -/
def FloorFlipInput {p : ℕ} [InductionBound.{u} p] [CharP k p] (U : Variety k) : Prop :=
  ∀ (s : Stage U) (Z : Variety k) (f : Modification s.X Z), InScope p s.X →
    Contraction f.f → Small f → RankOne f.f → Ample f.f (-s.D) →
    ∀ P : Prime s.X, s.B P = 1 → Ample f.f (-P.divisor) → FlipExists f s.K s.B

private theorem realWallPullback (a : Modification X Y) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (Z : Curve X) (D : Divisor X) (hD : RCartier D)
    (hzero : degree Z D = 0)
    (hdesc : ∀ A, QCartier A → degree Z A = 0 → Graphs.Descends a.f A) :
    ∃ T, RCartier T ∧ PullsTo a T D := by
  obtain ⟨r, c, A, hA, rfl⟩ := hD
  let F (w : Fin r → ℝ) := ∑ i, w i • A i
  let S : Set (Fin r → ℝ) := {w | ∃ T, RCartier T ∧ PullsTo a T (F w)}
  have hconv : Convex ℝ S := by
    intro u hu v hv t s _ _ _
    obtain ⟨L, hL, hLp⟩ := hu
    obtain ⟨M, hM, hMp⟩ := hv
    refine ⟨t • L+s • M, Session1.realAdd (Session1.realSmul hL _) (Session1.realSmul hM _), ?_⟩
    have hf : F (t • u+s • v) = t • F u+s • F v := by
      simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
        Finset.smul_sum, mul_smul]
    rw [hf]
    exact pullbackLinear a _ _ _ _ (Session4.pullsSmul a hLp t) hMp s
  choose z hz using fun i => integralDegree hx Z (A i) (hA i)
  have hdegree (w : Fin r → ℝ) : degree Z (F w) = ∑ i, w i * (z i : ℝ) := by
    change degree Z (∑ i, w i • A i) = ∑ i, w i * (z i : ℝ)
    rw [Session1.degree_sum hx Z _ _ (fun i => Session1.realSmul (Session1.realCartier (hA i)) _)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Session1.degree_smul hx Z (Session1.realCartier (hA i)), hz i]
  have hcoeff := (hdegree c).symm.trans hzero
  change c ∈ S
  apply convexHull_min (Set.Subset.refl S) hconv
  apply Session5.rationalHull c ∅ S
  intro f _ _ hf
  choose q hq using hf
  have hfz (i : Fin r) : f (c i * (z i : ℝ)) = f (c i) * z i := by
    simpa only [Rat.cast_intCast, mul_comm] using Session5.linear_rat_mul f (z i : ℚ) (c i)
  have hFzero : degree Z (F (fun i => f (c i))) = 0 := by
    rw [hdegree]
    have hmap := congrArg f hcoeff
    simpa only [map_sum, hfz, map_zero] using hmap
  have hFq : QCartier (F (fun i => f (c i))) := by
    simp only [F, hq]
    exact Session4.rationalCartierSum q A hA
  obtain ⟨m, hm, htwist⟩ := hdesc _ hFq hFzero
  have ht : BaseTwist (a.f ≫ 𝟙 Y.S) (m • F (fun i => f (c i))) := by
    simpa only [Category.comp_id] using htwist
  obtain ⟨T, hT, hTp⟩ := Session5.downTwist a hy hx ht
  have hscaled := Session4.pullsSmul a hTp (m : ℝ)⁻¹
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),
    one_smul] at hscaled
  exact ⟨_, Session1.realSmul (Session1.realCartier hT.1) _, hscaled⟩

/-- A chosen negative floor ray at a nef threshold determines a marked
wall once the prime-floor flip is available. -/
theorem floorWallFromContraction (s : Stage U) (u : ℝ) (hNef : Nef s.π (s.D+u • s.C))
    (α : CurveClass s.X) (hα : Extremal s.π α) (hαneg : α s.D < 0)
    (hwall : α (s.D+u • s.C) = 0) (hP : Graphs.SeesFloor s.B α)
    (hCon : ∃ (T : Variety k) (a : Modification s.X T) (ρ : T.S ⟶ U.S),
      a.f ≫ ρ = s.π ∧ ProjectiveOver ρ ∧ Contraction a.f ∧ RankOne a.f ∧
      (∀ C : Curve s.X, C.Vertical s.π → (C.Vertical a.f ↔ OnRay α C.cls)) ∧
      (∀ P : Divisor s.X, QCartier P → α P = 0 → Graphs.Descends a.f P) ∧
      (¬ Small a → QFactorial T))
    (hCurve : ∃ Z : Curve s.X, Z.Vertical s.π ∧ OnRay α Z.cls ∧ 0 < -degree Z s.D)
    (hFlip : ∀ (Z : Variety k) (f : Modification s.X Z), Contraction f.f → Small f → RankOne f.f →
      Ample f.f (-s.D) → ∀ P : Prime s.X, s.B P = 1 → Ample f.f (-P.divisor) →
      FlipExists f s.K s.B) :
    ∃ (t : Stage U) (w : Wall s t u), w.FloorNegative ∧ Nef t.π (t.D+u • t.C) := by
  have hsub := s.pair.1.2.1
  have hx := hsub.1
  have hreal := realCartierOfFactorial s.fac
  obtain ⟨Y, a, ρ, haρ, hρ, hac, har, hcurves, hdesc, hYfac⟩ := hCon
  obtain ⟨Z,hZv,⟨m,hm,hZ⟩,hZneg⟩ := hCurve
  have hz (T : Divisor s.X) (hT : RCartier T) : degree Z T = m * α T := by
    have he := congrFun hZ T
    change Z.cls T = m * α T at he
    simpa [Curve.cls, hT] using he
  have hs' : m ≠ 0 := by
    intro hs0
    rw [hz _ hsub.2.2, hs0, zero_mul, neg_zero] at hZneg
    exact (lt_irrefl 0 hZneg)
  obtain ⟨H, hH, hHpull⟩ := realWallPullback a hx hac.2.1 Z _ (hreal (s.D+u • s.C))
    (by rw [hz _ (hreal (s.D+u • s.C)), hwall, mul_zero]) (fun A hA hdeg =>
      hdesc A hA ((mul_eq_zero.mp ((hz A (hreal A)).symm.trans hdeg)).resolve_left hs'))
  have haNeg (D : Divisor s.X) (hD : α D < 0) : Ample a.f (-D) := by
    obtain ⟨L, hL, _⟩ := Session1.effectiveAmple hx a.projective
    have hLa := Session1.ampleOfCartier hL
    have hLr := Session1.realCartier hL.1
    have hZf := (hcurves Z hZv).mpr ⟨m, hm, hZ⟩
    have hZ0 : Z.cls ≠ 0 := by
      intro he
      have hz0 := hZ
      rw [he] at hz0
      have hval := congrFun hz0 s.D
      change 0 = m * α (s.D) at hval
      exact hs' ((mul_eq_zero.mp hval.symm).resolve_right hαneg.ne)
    have hLZ := (ampleConeCriterion a.f a.projective hx _ hLr).mp hLa
      Z.cls (Session1.curve_mem hZf) hZ0
    have hαL : 0 < α L := pos_of_mul_pos_right (by
      simpa only [Curve.cls, if_pos hLr, hz L hLr] using hLZ) hm
    have zeroEval {T : Variety k} {f : s.X.S ⟶ T.S} (β : CurveClass s.X) (hb : β ∈ Cone f) :
        β 0 = 0 := by
      simpa using (Session1.cone_linear hx (Session1.realZero (X := s.X))
        Session1.realZero 1 hb).symm
    have hnegEval : α (-D) = -α D := by
      simpa only [zero_add, neg_one_smul, zeroEval α hα.1, neg_one_mul] using
        Session1.cone_linear hx Session1.realZero (hreal D) (-1) hα.1
    let q := -α D / α L
    have hq : 0 < q := div_pos (neg_pos.mpr hD) hαL
    have hscaled : q * α L = -α D := div_mul_cancel₀ _ hαL.ne'
    have hdeg (Ct : Curve s.X) (hCt : Ct.Vertical a.f) : degree Ct (-D) = degree Ct (q • L) := by
      have hCtπ : Ct.Vertical s.π := by
        rw [← haρ]
        exact fun x y => congrArg ρ (hCt x y)
      obtain ⟨t, _, ht⟩ := (hcurves Ct hCtπ).mp hCt
      have hev (M : Divisor s.X) (hM : RCartier M) : degree Ct M = t * α M := by
        have he := congrFun ht M
        change Ct.cls M = t * α M at he
        simpa [Curve.cls, hM] using he
      rw [hev _ (hreal (-D)), hnegEval, Session1.degree_smul hx Ct hLr, hev L hLr,
        mul_left_comm q, hscaled]
    apply (ampleConeCriterion a.f a.projective hx _ (hreal (-D))).mpr
    intro β hβ hβ0
    have hS := Session1.cone_eq (hreal (-D)) (Session1.realSmul hLr q) hdeg hβ
    have hβL := (ampleConeCriterion a.f a.projective hx _ hLr).mp hLa β hβ hβ0
    have hβeq : β (q • L) = q * β L := by
      simpa only [zero_add, zeroEval β hβ] using
        Session1.cone_linear hx Session1.realZero hLr q hβ
    rw [hS, hβeq]
    exact mul_pos hq hβL
  have hampleAdjoint := haNeg (s.D) hαneg
  obtain ⟨P, hPB, hPneg⟩ := hP
  have hampleFloor := haNeg P.divisor hPneg
  obtain ⟨t,w,hw,ht⟩ := completeFloorWall hNef a hac har ρ hρ haρ hampleAdjoint
    (fun hs => hFlip Y a hac hs har hampleAdjoint P hPB hampleFloor) hYfac H hH hHpull P hPB hampleFloor
  exact ⟨t,w,hw,ht⟩

end BCHM.Session4
end
end
