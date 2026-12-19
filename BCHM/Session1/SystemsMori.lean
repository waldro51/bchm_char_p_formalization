module

import BCHM.Session1.SystemsScalingStep
public import BCHM.Session1.SystemsProgram
public import BCHM.Session1.SystemsScaling
public import BCHM.Types.Systems
import BCHM.Session1.SystemsNegative
import BCHM.Session1.SystemsTwists
import BCHM.Session4.DirRepresentative
import BCHM.Session4.ExWallInterval
import BCHM.Session5.MovNef
import BCHM.Session5.Ample
import BCHM.Session1.Linear
import BCHM.Divisors
import BCHM.Numerical
import BCHM.Cone
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-! Scaling the actual difference between a klt representative and the original
boundary makes the latter the fixed parameter −1 on every model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Marked
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {U X Z : Variety k}
    {K B A C D : Divisor X} {π : X.S ⟶ U.S} {f : X.S ⟶ Z.S}
    {p : ℕ} [CharP k p]

theorem scale {c : ℝ} (ha : Ample π A) (hc : 0 < c) : Ample π (c • A) := by
  obtain ⟨r,t,M,hM,rfl⟩ := ha
  exact ⟨r,fun i => c*t i,M,fun i => ⟨mul_pos hc (hM i).1,(hM i).2⟩,
    by simp only [Finset.smul_sum,mul_smul]⟩

theorem lowerAmple (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (ha : Ample π A) (hd : RCartier D) (h : NumEq π A D) : Ample π D := by
  have hc := ampleReal ha
  apply (ampleConeCriterion _ hπ hx D hd).mpr
  intro α hα hne
  rw [← cone_eq hc hd (fun C hv => degree_eq hx hc hd h hv) hα]
  exact (ampleConeCriterion _ hπ hx A hc).mp ha α hα hne

theorem upper (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (ha : Ample π A) (hd : RCartier D) :
    ∃ b : ℝ, 0 < b ∧ Nef π (D + b • A) := by
  obtain ⟨t,ht,h⟩ := ampleOpen _ hπ hx _ _ ha hd
  have hu := half_pos ht
  have ha' := scale (h _ (show |t/2| < t by rw [abs_of_pos hu];exact half_lt_self ht))
    (inv_pos.mpr hu)
  rw [smul_add,inv_smul_smul₀ hu.ne',add_comm] at ha'
  exact ⟨_,inv_pos.mpr hu,Session5.nefOfAmple ha'⟩

private theorem endpointSign {H : Divisor Z} {u : ℝ} (hf : Contraction f)
    (hx : IsNormal X.S) (hq : QFactorial X) (ha : Ample f (-D)) (hu : 0 < u)
    (hr : Restricts f H (D+u • C)) : Ample f (-(D-C)) := by
  have hdeg (T : Curve X) (hv : T.Vertical f) : degree T (D+u • C) = 0 := by
    rcases NV.restrictDegree hf.2.1 hx f hf.1.2 hr T with h|⟨T',he,_⟩
    · exact h
    obtain ⟨x,y,hxy⟩ := T'.nonconstant
    obtain ⟨a,ha⟩ := he ▸ Set.mem_range_self (f := T'.f) x
    obtain ⟨b,hb⟩ := he ▸ Set.mem_range_self (f := T'.f) y
    exact (hxy (ha.symm.trans ((hv a b).trans hb))).elim
  have h := realCartierOfFactorial hq
  have hpos : 0 < 1 + u⁻¹ := by positivity
  have ha' := scale ha hpos
  apply lowerAmple hx hf.1 ha' (h _)
  refine ⟨h _,fun T hv => ?_⟩
  have hc := hdeg T hv
  rw [linearDegree hx _ _ _ _ (h _) (h _)] at hc
  have he := congrArg (fun x : ℝ => u⁻¹*x) hc
  rw [mul_add,inv_mul_cancel_left₀ hu.ne',mul_zero] at he
  have hs (A B : Divisor X) : degree T (A-B) = degree T A - degree T B := by
    simpa [sub_eq_add_neg] using linearDegree hx T A B (-1) (h _) (h _)
  have hn (A : Divisor X) : degree T (-A) = -degree T A := by
    simpa using degree_smul hx T (h A) (-1)
  rw [hs,degree_smul hx T (h _),hn,hn,hs]
  linarith


set_option maxHeartbeats 800000 in
private theorem perturb (hp : p.Prime) (hπ : ProjectiveOver π)
    (hq : QFactorial X) (hl : Dlt K B) (hn : ¬ PseudoEffective π (K+B)) :
    ∃ G, KltPair K G ∧ Ample π (G-B) ∧ ¬ PseudoEffective π (K+G) := by
  have hx := hl.1.2.1.1
  have hD := hl.1.2.1.2.2
  have hn' : ¬ (∀ A, Ample π A → ∀ t : ℝ, 0 < t → Big π (K+B+t • A)) :=
    fun h => hn ⟨hD,h⟩
  push Not at hn'
  obtain ⟨A,ha,t,ht,hfail⟩ := hn'
  let H := (t/2) • A
  have hamp := scale ha (half_pos ht)
  obtain ⟨ε,hε,hopen⟩ := ampleOpen _ hπ hx H B hamp (realCartierOfFactorial hq _)
  let u := min 1 (ε/2)
  have hu : 0 < u := lt_min one_pos (half_pos hε)
  have hu' : 0 ≤ 1-u := sub_nonneg.mpr (min_le_left ..)
  have hL := Directed.dlt_lower hl (realCartierOfFactorial hq _)
    (smul_nonneg hu' hl.1.1)
    (smul_le_of_le_one_left hl.1.1 (sub_le_self _ hu.le))
  have hs (P : Prime X) : ((1-u) • B) P ≠ 1 := by
    rw [Finsupp.smul_apply,smul_eq_mul]
    exact ((mul_le_of_le_one_right hu' (hl.1.2.bound P)).trans_lt (sub_lt_self _ hu)).ne
  have hamp' := hopen u (by rw [abs_of_pos hu];exact (min_le_right _ _).trans_lt (half_lt_self hε))
  obtain ⟨G,hG,_,he⟩ := Directed.add_ample_klt hp hπ hL hs _ hamp'
  have he' : RelLinEq π H (G-B) := by
    obtain ⟨n,c,D,hc,he⟩ := he
    refine ⟨n,c,D,hc,?_⟩
    rw [← he,sub_smul,one_smul]
    abel
  refine ⟨G,hG,lowerAmple hx hπ hamp (realCartierOfFactorial hq _)
    (numericalOfLinear _ hπ hx _ _ he'),fun h => hfail ?_⟩
  refine bigOfNumerical _ hπ hx (K+G+H) _ ?_ (h.2 _ ha _ (half_pos ht))
  apply numericalOfLinear _ hπ hx
  obtain ⟨n,c,D,hc,he⟩ := he'
  refine ⟨n,fun i => -c i,D,hc,?_⟩
  simp only [neg_smul,Finset.sum_neg_distrib,← he]
  rw [show t • A = H + H from by dsimp [H]; rw [← add_smul,add_halves]]
  abel


set_option maxHeartbeats 1000000 in
/-- Run a rationally factorial dlt pair to a Mori contraction by ample
scaling. A property of the original marked boundaries is carried along
whenever it is preserved by the walls at the fixed lower parameter. -/
theorem moriProgram (hp : p.Prime) (hr : InRange p X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim X.S ≤ n₀) (hπ : ProjectiveOver π)
    (hq : QFactorial X) (hl : Dlt K B) (hn : ¬ PseudoEffective π (K+B))
    (P : ∀ Y : Variety k, (Y.S ⟶ U.S) → Divisor Y → Divisor Y → Prop)
    (hi : P X π K B)
    (step : ∀ {s t : Stage U} {u : ℝ} (w : Wall s t u), 0 < u →
      Dlt s.K (s.B-s.C) → Dlt t.K (t.B-t.C) →
      P s.X s.π s.K (s.B-s.C) → P t.X t.π t.K (t.B-t.C)) :
    ∃ (Y Z : Variety k) (ρ : Y.S ⟶ U.S) (f : Y.S ⟶ Z.S) (q : Z.S ⟶ U.S)
      (J G : Divisor Y), Contraction f ∧ RankOne f ∧ ProjectiveOver q ∧ f ≫ q = ρ ∧
      topologicalKrullDim Z.S < topologicalKrullDim Y.S ∧ Ample f (-(J+G)) ∧
      QFactorial Y ∧ Dlt J G ∧ P Y ρ J G := by
  obtain ⟨G,hG,ha,hn'⟩ := perturb hp hπ hq hl hn
  let r : Stage U := ⟨X,π,hπ,hq,K,G,G-B,MarkedScaling.dltOfKlt hG⟩
  obtain ⟨b,hb,hup⟩ := upper hG.1.1 hπ ha hG.1.2.2
  obtain ⟨s,v,m,hzero,_,hseg,_,hm⟩ :=
    MarkedScaling.endpoint hp r hr pr hd₀ hG ha b hb hup (Or.inl hn')
  have h (i : ℕ) (hi' : i ≤ m) :
      Dlt (s i).K ((s i).B-(s i).C) ∧ P (s i).X (s i).π (s i).K ((s i).B-(s i).C) := by
    induction i with
    | zero =>
      rw [hzero]
      change Dlt K (G-(G-B)) ∧ P X π K (G-(G-B))
      rw [sub_sub_cancel]
      exact ⟨hl,hi⟩
    | succ i ih =>
      obtain ⟨hd,hP⟩ := ih (by omega)
      obtain ⟨w⟩ := (hseg.2 i hi').2
      have hv := (hseg.1 (i+1) hi').2.1
      have ht : Dlt (s (i+1)).K ((s (i+1)).B-(s (i+1)).C) := by
        simpa only [neg_one_smul,← sub_eq_add_neg] using
          Session4.dltBelowWall w hv (-1) (by linarith)
            (by simpa only [neg_one_smul,← sub_eq_add_neg] using hd)
      exact ⟨ht,step w hv hd ht hP⟩
  obtain ⟨u,hu,_,Z,f,q,hf,hq',he,hR,hd,ha',_,H,hH⟩ := hm hn'
  obtain ⟨hl',hP⟩ := h m le_rfl
  refine ⟨(s m).X,Z,(s m).π,f,q,(s m).K,(s m).B-(s m).C,hf,hR,hq',he,hd,?_,
    (s m).fac,hl',hP⟩
  rw [← add_sub_assoc]
  exact endpointSign hf hl'.1.2.1.1 (s m).fac ha' hu hH


section Absolute
variable {K B : Divisor X}

theorem proportional (hx : IsNormal X.S) (hf : Contraction f) (hq : QFactorial X)
    (hr : RankOne f) (ha : Ample f A) (D : Divisor X) :
    ∃ t : ℝ, ∀ T : Curve X, T.Vertical f → degree T D = t * degree T A := by
  obtain ⟨H,hH,hne,h⟩ := hr
  obtain ⟨a,ha'⟩ := h A (ampleReal ha)
  obtain ⟨b,hb⟩ := h D (realCartierOfFactorial hq _)
  have had (T : Curve X) (hv : T.Vertical f) : degree T A = a * degree T H :=
    (degree_eq hx (ampleReal ha) (realSmul hH _) ha' hv).trans (degree_smul hx T hH a)
  have ha0 : a ≠ 0 := by
    intro hzero
    apply hne
    refine ⟨by rwa [sub_zero],fun T hv => ?_⟩
    rw [sub_zero]
    by_contra hn
    have hne' : T.cls ≠ 0 := fun he => hn (by simpa [Curve.cls,hH] using congrFun he H)
    have ht := (ampleConeCriterion _ hf.1 hx A (ampleReal ha)).mp ha _ (curve_mem hv) hne'
    simp [Curve.cls,ampleReal ha,had T hv,hzero] at ht
  refine ⟨b/a,fun T hv => ?_⟩
  rw [degree_eq hx (realCartierOfFactorial hq _) (realSmul hH _) hb hv,
    degree_smul hx T hH,had T hv,← mul_assoc,div_mul_cancel₀ _ ha0]

theorem bareAmple (hx : IsNormal X.S) (hz : IsIso Z.toSpec)
    (hf : Contraction f) (hq : QFactorial X) (hr : RankOne f) (ha : Ample f (-(K+B)))
    (hb : 0 ≤ B) (hB : RationalDiv B) : Ample f (-K) := by
  by_cases h0 : B = 0
  · simpa [h0] using ha
  obtain ⟨t,ht⟩ := proportional hx hf hq hr ha B
  have h := realCartierOfFactorial hq
  have ht' : 0 ≤ t := by
    by_contra! hlt
    have ha' : Ample f (-B) := by
      apply lowerAmple hx hf.1 (scale ha (neg_pos.mpr hlt)) (h _)
      refine ⟨h _,fun T hv => ?_⟩
      rw [sub_neg_eq_add,← one_smul ℝ B,linearDegree hx _ _ _ _ (h _) (h _),
        degree_smul hx T (h _),ht T hv,one_smul]
      ring
    have hpos : ∃ P, 0 < B P := by
      by_contra! hnone
      exact h0 (le_antisymm hnone hb)
    obtain ⟨P,hP⟩ := hpos
    have hh : Horizontal f P := Z.toSpec.homeomorph.injective (Subsingleton.elim _ _)
    have he : QRel f (-(-B)) B := by
      change (-(-B))-B ∈ rationalTwists f
      rw [neg_neg,sub_self]
      exact (rationalTwists f).zero_mem
    exact antiHorizontal hx hf hB hb he hh hP ⟨h _,fun A hA s hs =>
      ⟨_,(Session5.nefOfAmple ha').2 _ hA s hs,le_rfl⟩⟩
  apply lowerAmple hx hf.1 (scale ha (show 0 < 1+t by positivity)) (h _)
  refine ⟨h _,fun T hv => ?_⟩
  rw [show (1+t) • (-(K+B)) - (-K) = -B + t • (-(K+B)) from by
    rw [add_smul,one_smul]; abel,linearDegree hx _ _ _ _ (h _) (h _),
    ← neg_one_smul ℝ B,degree_smul hx T (h _),ht T hv]
  ring

end Absolute

end BCHM.Bounded.Marked
end
