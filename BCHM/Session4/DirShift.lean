module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.DirShiftBase
import BCHM.Session4.DirIso
import BCHM.Session4.DirSpread
import BCHM.Session4.Perturb
import BCHM.Session4.DirSupport
import BCHM.Session4.NonLocus
import BCHM.Session4.Strict
import BCHM.Session4.DirWall
import BCHM.Session4.ExPullback
import BCHM.Session5.Box
import BCHM.Session5.MovNef
import BCHM.Session5.Relative
import BCHM.Dilution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The programme over the ground field uses an actual dlt limiting
boundary. Replace the representative separately for each persistent
unit divisor and translate the scaling parameter so that the new
boundary is dlt throughout a neighbourhood of the limit. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Directed
open Session4 Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]
    {X W U : Variety k} {K B A : Divisor X} {P : Prime X}
    {s t : Stage U} {v β : ℝ}

private theorem unique_margin (hp : p.Prime)
    (hf : QFactorial X) (h : Dlt K B) (hu : UniqueZero K B P)
    (hA : 0 ≤ A) (ha : A P = 0) : ∃ t : ℝ, 0 < t ∧ SubLC K (B+t • A) := by
  obtain ⟨W,a,L,G,H,hw,hl,hk,hg,hh,hs⟩ :=
    resolvePencil hp h.1.2.1 A (realCartierOfFactorial hf A)
  obtain ⟨t,ht,hup⟩ := upperPerturbation G H
  have hsub : SubPair K (B+t • A) :=
    ⟨h.1.2.1.1,h.1.2.1.2.1,realCartierOfFactorial hf _⟩
  have hs' : SubPair L (G+t • H) :=
    ⟨hw,hl,Dilution.realCartierOnRegular hw (fun x => (hs t x).1) _⟩
  have he : PullsTo a (K+(B+t • A)) (L+(G+t • H)) := by
    simpa only [add_assoc] using pullbackLinear a _ _ _ _ hg hh t
  refine ⟨t,ht,subLCDescends a hw K _ L _ hsub hk he
    ((sncSubLC L _ hs' (hs t)).mpr (fun E => ?_))⟩
  have hb : G E ≤ 1 := by
    have hbound := lc_bound h.1.2 hw hl hk (hg E)
    rw [Finsupp.add_apply] at hbound
    linarith only [hbound]
  rcases hb.eq_or_lt with hE|hE
  · have hc : a.f E.val = P.val := hu W hw a E
      ⟨L,hl,hk,by simpa [hE,add_comm] using hg E⟩
    have h0 : H E = 0 := (NV.pullPush a h.1.2.1.1 hh P E hc).trans ha
    simp [hE,h0]
  exact (hup E hE).le

structure Translated (s : Stage U) (P : Prime s.X) (β : ℝ) where
  B : Divisor s.X
  pair : Dlt s.K B
  rel : RelLinEq s.π B (s.B+β • s.C)
  unit : B P = 1
  unique : UniqueZero s.K B P

private theorem translate_next (w : Wall s t v) (hv : 0 < v) (hβ : β < v)
    {Q : Prime t.X} (hQ : t.B Q = 1) {P : Prime s.X} (he : preceding w Q = P)
    (D : Translated s P β) :
    ∃ E : Translated t Q β, SameTransform w.a w.b D.B E.B := by
  subst P
  have hx := s.pair.1.2.1.1
  obtain ⟨G,hg,_⟩ := transformUnique hx (wallMark w) D.B
  obtain ⟨M,N,hm,hn,hle⟩ := wall_effective w β hβ.le hv
  rw [Stage.D,add_assoc] at hm hn
  have htr : SameTransform w.a w.b (s.B+β • s.C) (t.B+β • t.C) := by
    intro E P Q hP hQ
    simp only [Finsupp.add_apply,Finsupp.smul_apply,w.boundary E P Q hP hQ,w.scaling E P Q hP hQ]
  obtain ⟨he',M',N',hm',hn',hle'⟩ :=
    adjust_graph (wallMark w) hx hm hn hle D.rel hg htr
  have hL := t.pair.1.2.1.2.1
  have hG := realCartierOfFactorial t.fac (t.K+G)
  have hzero := unique_over (wallMark w) D.pair.1.2 D.unique hL (wall_canonical w)
    hG hm' hn' hle' (J := overPrime w Q) rfl (overPrime_eq w Q)
  have hsub := compare_lc (wallMark w) D.pair.1.2 hL (wall_canonical w) hG hm' hn' hle'
  have hpos := transform_nonneg (wallMark w) hg D.pair.1.1
  have hpair := dlt_of_unique t.pair hQ ⟨hpos,hsub⟩ hzero
  have hunit : G Q = 1 := (hg _ _ _ rfl (overPrime_eq w Q)).trans D.unit
  exact ⟨⟨G,hpair,he',hunit,hzero⟩,hg⟩

private theorem shifted_degree (a : Modification X W) (hx : IsNormal X.S) (hw : IsNormal W.S)
    (hf : QFactorial X) {D C : Divisor X} {H : Divisor W}
    (h : Restricts a.f H (D+v • C)) (hv : 0 < v) (β : ℝ)
    (R : Curve X) (hr : R.Vertical a.f) :
    degree R (D+β • C) = (1-β/v)*degree R D := by
  have hz : degree R (D+v • C) = 0 := by
    rcases NV.restrictDegree hw hx _ a.projective.2 h R with h|⟨T,ht,_⟩
    · exact h
    obtain ⟨x,y,hn⟩ := T.nonconstant
    obtain ⟨u,hu⟩ := ht.subset (Set.mem_range_self x)
    obtain ⟨z,hz⟩ := ht.subset (Set.mem_range_self y)
    exact (hn (hu.symm.trans ((hr u z).trans hz))).elim
  have hD := realCartierOfFactorial hf D
  have hC := realCartierOfFactorial hf C
  rw [linearDegree hx R _ _ _ hD hC] at hz ⊢
  rw [show degree R D = -(v * degree R C) by linarith only [hz]]
  field_simp
  ring

private theorem ample_by_degree {D G : Divisor X} {f : X.S ⟶ W.S}
    (hp : ProjectiveOver f) (hx : IsNormal X.S) (hf : QFactorial X)
    (ha : Ample f D) {c : ℝ} (hc : 0 < c)
    (he : ∀ R : Curve X, R.Vertical f → degree R G = c * degree R D) : Ample f G := by
  have hg := realCartierOfFactorial hf G
  have hd := realCartierOfFactorial hf (c • D)
  have haux (R : Curve X) (hr : R.Vertical f) : degree R G = degree R (c • D) := by
    rw [degree_smul hx R (ampleReal ha),he _ hr]
  apply (ampleConeCriterion _ hp hx _ hg).mpr
  intro α hα hnz
  rw [cone_eq hg hd haux hα]
  exact (ampleConeCriterion _ hp hx _ hd).mp (Session5.scaleAmple ha hc) α hα hnz

private def translate_wall (w : Wall s t v) (hv : 0 < v) (hβ : β < v)
    {P : Prime s.X} {Q : Prime t.X} (D : Translated s P β) (E : Translated t Q β)
    (ht : SameTransform w.a w.b D.B E.B) :
    Wall (altered s D.B D.pair) (altered t E.B E.pair) (v-β) := by
  have hpos := sub_pos.mpr ((div_lt_one hv).mpr hβ)
  have hL : Ample w.f.f (-(s.D+β • s.C)) := by
    apply ample_by_degree w.f.projective s.pair.1.2.1.1 s.fac w.neg hpos
    intro R hr
    obtain ⟨H,h,_⟩ := w.descent
    rw [degreeNeg s.pair.1.2.1.1 R (realCartierOfFactorial s.fac _),
      degreeNeg s.pair.1.2.1.1 R (realCartierOfFactorial s.fac _),mul_neg,
      shifted_degree w.f s.pair.1.2.1.1 w.cf.2.1 s.fac h hv β R hr]
  have hR : Ample w.g.f (t.D+β • t.C) := by
    obtain ⟨H,_,h⟩ := w.descent
    exact ample_by_degree w.g.projective t.pair.1.2.1.1 t.fac w.pos hpos
      (shifted_degree w.g t.pair.1.2.1.1 w.cg.2.1 t.fac h hv β)
  have he : RelLinEq s.π (D.B-β • s.C) s.B := D.rel.congrDiff (by abel)
  have ht' : SameTransform w.a w.b (D.B-β • s.C) (E.B-β • t.C) := by
    intro J P Q hP hQ
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,ht J P Q hP hQ,w.scaling J P Q hP hQ]
  have h₁ : s.K+(D.B-β • s.C)+v • s.C = s.K+D.B+(v-β) • s.C := by rw [sub_smul]; abel
  have h₂ : t.K+(E.B-β • t.C)+v • t.C = t.K+E.B+(v-β) • t.C := by rw [sub_smul]; abel
  exact { w with
    neg := ample_change s.proj s.pair.1.2.1.1 s.fac w.f w.left hL
      (D.rel.symm.congrDiff (by change -(s.K+D.B) - -(s.K+s.B+β • s.C) = _; abel))
    pos := ample_change t.proj t.pair.1.2.1.1 t.fac w.g w.right hR
      (E.rel.congrDiff (by change t.K+E.B-(t.K+t.B+β • t.C) = _; abel))
    boundary := ht
    nef := h₁ ▸ nef_change (s := s) he w.nef
    descent := by
      obtain ⟨H,h,h'⟩ := change_descends w he ht'
      rw [h₁] at h
      rw [h₂] at h'
      exact ⟨H,h,h'⟩ }

private theorem translate_start (hp : p.Prime) {u δ : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ s.C)
    (hd : 0 < δ) (hctl : δ • s.C ≤ Fraction s.B)
    {F : Divisor s.X} (hf : Dlt s.K F) (he : RelLinEq s.π F (s.B+u • s.C))
    (ha : AmpleFraction s.π F)
    {P : Prime s.X} (hP : s.B P = 1) (hPF : F P = 1) :
    ∃ (ε : ℝ) (D : Translated s P ((1-ε)*u)), 0 < ε ∧
      (ε*δ) • s.C ≤ Fraction D.B ∧ Dlt s.K (D.B+(ε*u) • s.C) ∧
      AmpleFraction s.π (D.B+(ε*u) • s.C) := by
  have h0 : s.C P = 0 := by
    have hh := hctl P
    simp only [Fraction,Finsupp.filter_apply,hP,ne_eq,not_true_eq_false,
      ite_false,Finsupp.smul_apply,smul_eq_mul] at hh
    exact le_antisymm (nonpos_of_mul_nonpos_right hh hd) (hc P)
  obtain ⟨A,hA,hamp,hfrac⟩ := ha
  obtain ⟨G,hg,hlin,hunits,hlow⟩ := one_unit hp s.proj s.fac hf hPF hA hamp hfrac
    (half_pos one_pos) le_rfl
  have hGP := (hunits P).mpr rfl
  let H := (s.B+u • s.C)-P.divisor
  have hHP : H P = 0 := by simp [H,hP,h0,Prime.divisor]
  have hH : 0 ≤ H := by
    intro Q
    by_cases hh : P = Q
    · subst Q
      exact hHP.ge
    simpa [H,Prime.divisor,hh] using (add_nonneg s.pair.1.1 (smul_nonneg hu hc) :
      0 ≤ s.B+u • s.C) Q
  obtain ⟨t,ht,ht'⟩ := unique_margin hp s.fac hg (dlt_unique hp hg hunits) hH hHP
  obtain ⟨ε,hε,hε'⟩ := exists_between (lt_min ht one_pos)
  have hεt := hε'.trans_le (min_le_left ..)
  have hε1 := sub_pos.mpr (hε'.trans_le (min_le_right ..))
  let B := (1-ε) • G + ε • s.B
  let J := B + (ε*u) • s.C
  have hBP : B P = 1 := by simp [B,hGP,hP]
  have hJP : J P = 1 := by simp [J,hBP,h0]
  have hb : 0 ≤ B := add_nonneg (smul_nonneg hε1.le hg.1.1) (smul_nonneg hε.le s.pair.1.1)
  have hbj : B ≤ J := le_add_of_nonneg_right (smul_nonneg (mul_nonneg hε.le hu) hc)
  have hj : J ≤ G + ε • H := by
    have he : P.divisor ≤ G := by
      intro Q
      by_cases e : P = Q
      · subst Q
        simp [hGP,Prime.divisor]
      simpa [Prime.divisor,e] using hg.1.1 Q
    have hm := smul_le_smul_of_nonneg_left he hε.le
    apply sub_nonneg.mp
    rw [show G+ε • H-J = ε • G-ε • P.divisor by unfold J B H; module]
    exact sub_nonneg.mpr hm
  have hdJ := dlt_lower (dlt_interior s.fac hg hH ht' hε.le hεt)
    (realCartierOfFactorial s.fac _) (hb.trans hbj) hj
  have hdB := dlt_lower hdJ (realCartierOfFactorial s.fac _) hb hbj
  have hunit (Q) (hQ : J Q = 1) : Q = P := by
    apply (hunits Q).mp
    have h₁ := hj Q
    have h₂ := ht'.bound Q
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at h₁ h₂
    have hzero : H Q = 0 := le_antisymm (le_of_not_gt fun hpos =>
      by linarith only [h₁,h₂,hQ,mul_lt_mul_of_pos_right hεt hpos]) (hH Q)
    rw [hzero,mul_zero,add_zero] at h₁ h₂
    exact le_antisymm h₂ (hQ.symm.le.trans h₁)
  have hbuni (Q) : B Q = 1 ↔ Q = P := by
    refine ⟨fun hQ => hunit Q ?_,fun e => e ▸ hBP⟩
    exact le_antisymm (hdJ.1.2.bound Q) (hQ.symm.le.trans (hbj Q))
  have hlin' : RelLinEq s.π B (s.B+((1-ε)*u) • s.C) :=
    ((hlin.trans he).smul (1-ε)).congrDiff (by unfold B; module)
  let D : Translated s P ((1-ε)*u) :=
    ⟨B,hdB,hlin',hBP,dlt_unique hp hdB hbuni⟩
  refine ⟨ε,D,hε,?_,hdJ,?_⟩
  · change (ε*δ) • s.C ≤ Fraction B
    have hc' : (ε*δ) • s.C ≤ B := by
      rw [mul_smul]
      exact (smul_le_smul_of_nonneg_left (hctl.trans (fraction_le s.pair.1.1)) hε.le).trans
        (le_add_of_nonneg_left (smul_nonneg hε1.le hg.1.1))
    intro Q
    by_cases he : B Q = 1
    · rw [(hbuni Q).mp he]
      simp [Fraction,hBP,h0]
    simpa [Fraction,he] using hc' Q
  · change AmpleFraction s.π J
    let c := (1-ε)*(1-1/2)
    have hc' : 0 < c := mul_pos hε1 (by norm_num)
    refine ⟨c • A,smul_nonneg hc'.le hA,Session5.scaleAmple hamp hc',fun Q => ?_⟩
    have hA' : c • A ≤ J := by
      unfold c
      rw [mul_smul]
      have he : (1-(1:ℝ)/2) • A ≤ G :=
        (smul_le_smul_of_nonneg_left (hfrac.trans (fraction_le hf.1.1))
          (by norm_num : (0:ℝ) ≤ 1-1/2)).trans hlow
      exact ((smul_le_smul_of_nonneg_left he hε1.le).trans
        (le_add_of_nonneg_right (smul_nonneg hε.le s.pair.1.1))).trans hbj
    by_cases e : J Q = 1
    · rw [hunit Q e]
      have hz : A P = 0 := le_antisymm ((hfrac P).trans (by simp [Fraction,hPF])) (hA P)
      simp [Fraction,hJP,hz]
    simpa [Fraction,e] using hA' Q

private theorem on_other_side (w : Wall s t v) (Q : Prime t.X)
    (h : ∀ x ∈ (preceding w Q).locus, IsoAt w.f.f (w.f.f x)) :
    ∀ y ∈ Q.locus, IsoAt w.g.f (w.g.f y) := by
  have := isProper_of_isProjectiveMorphism _ w.b.projective.1
  have he : w.b.f '' (overPrime w Q).locus = Q.locus := by
    rw [Prime.locus,Prime.locus,← w.b.f.isClosedMap.closure_image_eq_of_continuous
      w.b.f.continuous,Set.image_singleton,overPrime_eq]
  rw [← he]
  rintro _ ⟨z,hz,rfl⟩
  apply iso_other w
  rw [← Scheme.Hom.comp_apply,← w.comm,Scheme.Hom.comp_apply]
  exact h _ ((specializes_iff_mem_closure.mpr hz).map w.a.f.continuous).mem_closure

theorem avoid_represented (hp : p.Prime) (r : Run U) (hr : InScope p (r.s 0).X)
    (hc : r.Controlled) {u : ℝ} (hu : 0 ≤ u) (hle : ∀ i, u ≤ r.u i)
    (hlim : Tendsto r.u atTop (𝓝 u)) {F : Divisor (r.s 0).X}
    (hf : Dlt (r.s 0).K F) (he : RelLinEq (r.s 0).π F ((r.s 0).B+u • (r.s 0).C))
    (hret : ∀ Q, (r.s 0).B Q = 1 → F Q = 1) (ha : AmpleFraction (r.s 0).π F) :
    ∀ᶠ i in atTop, (r.w i).Avoids := by
  apply avoids_of_tracks r
  intro P hP htr
  obtain ⟨hC,δ,hδ,hctl⟩ := hc
  obtain ⟨ε,D,hε,hD,hpair,hamp⟩ :=
    translate_start hp hu hC hδ hctl hf he ha (hP 0) (hret _ (hP 0))
  let β := (1-ε)*u
  have hβ (i) : β < r.u i := by
    rcases hu.eq_or_lt with hj|hj
    · simp only [β,← hj,mul_zero]
      exact r.pos i
    exact (mul_lt_of_lt_one_left hj (sub_lt_self 1 hε)).trans_le (hle i)
  let nextD := fun i (B : Translated (r.s i) (P i) β) =>
    translate_next (r.w i) (r.pos i) (hβ i) (hP (i+1)) (htr i) B
  let G : (i : ℕ) → Translated (r.s i) (P i) β :=
    Nat.rec (motive := fun i => Translated (r.s i) (P i) β) D
      (fun i B => (nextD i B).choose)
  have hG (i : ℕ) : SameTransform (r.w i).a (r.w i).b (G i).B (G (i+1)).B :=
    (nextD i (G i)).choose_spec
  let R : Run U := {
    s := fun i => altered (r.s i) (G i).B (G i).pair
    u := fun i => r.u i-β
    pos := fun i => sub_pos.mpr (hβ i)
    mono := fun i j hij => sub_le_sub (r.mono hij) le_rfl
    w := fun i => translate_wall (r.w i) (r.pos i) (hβ i) (G i) (G (i+1)) (hG i) }
  have hctrl : R.Controlled := ⟨hC,ε*δ,mul_pos hε hδ,hD⟩
  have hlim' : Tendsto R.u atTop (𝓝 (ε*u)) := by
    rw [show ε*u = u-β by unfold β; ring]
    exact hlim.sub_const _
  have havo := source_floor hp R hr hctrl hlim' hpair hamp
  unfold AvoidsTrack
  filter_upwards [havo] with i hi
  have hh (x) (hx : x ∈ (P i).locus) : IsoAt (r.w i).f.f ((r.w i).f.f x) :=
    hi x (Set.mem_iUnion₂.mpr ⟨P i,(G i).unit,hx⟩)
  refine ⟨hh,on_other_side (r.w i) (P (i+1)) ?_⟩
  rwa [htr i]

end BCHM.Directed
end
