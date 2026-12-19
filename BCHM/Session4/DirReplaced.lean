module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.DirRestart
import BCHM.Session4.ParameterBound
import BCHM.Valuations
import BCHM.Session4.Strict
import BCHM.Session4.NonLocus
import BCHM.Session2.ResolutionStalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import BCHM.Session4.DirTail
import Mathlib.Order.Filter.AtTopBot.Basic
public import BCHM.Session5.Relative
import BCHM.Session5.Twists
import BCHM.Session4.ExPullback
import Mathlib.Tactic.Abel
import BCHM.Session4.DirAmple
import BCHM.Dilution
import Mathlib.Tactic.Module
import BCHM.Session4.DirWall
import BCHM.Session5.Box
public import BCHM.Session4.DirTermination

public import BCHM.Session4.DirShiftBase

/-! Transport a replacement which retains a single prime throughout
a sequence of birational steps. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {s t : Stage U} {v : ℝ} {π : X.S ⟶ U.S}

structure Replacement (s : Stage U) (P : Prime s.X) where
  B : Divisor s.X
  pair : Dlt s.K B
  rel : RelLinEq s.π B s.B
  unit : B P = 1
  unique : UniqueZero s.K B P

theorem next_replacement (w : Wall s t v) (hv : 0 < v) {Q : Prime t.X}
    (hQ : t.B Q = 1) {P : Prime s.X} (he : preceding w Q = P) (D : Replacement s P) :
    ∃ E : Replacement t Q, SameTransform w.a w.b D.B E.B := by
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

private theorem one_unit_target {B H C : Divisor X} {δ c v : ℝ}
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 < δ) (hctl : δ • C ≤ Fraction B)
    (hv : 0 < v) (hsmall : c*(δ+v) ≤ δ/2)
    (hle : (1-c) • (B+v • C) ≤ H) :
    (1/2 : ℝ) • B ≤ H-v • C := by
  intro Q
  have h₁ : δ * C Q ≤ B Q := (hctl.trans (fraction_le hb)) Q
  have h₂ : 0 ≤ B Q := hb Q
  have h₃ : 0 ≤ C Q := hc Q
  have h₄ := hle Q
  simp only [Finsupp.smul_apply,Finsupp.add_apply,Finsupp.sub_apply,smul_eq_mul] at h₄ ⊢
  have hpos : 0 ≤ c ∨ c ≤ 0 := le_total _ _
  rcases hpos with hp|hp
  · apply le_of_mul_le_mul_left _ hd
    linarith only [mul_le_mul_of_nonneg_right hsmall h₂,mul_le_mul_of_nonneg_left h₁
      (mul_nonneg hp hv.le),mul_le_mul_of_nonneg_left h₄ hd.le]
  · linarith only [h₄,h₂,mul_nonpos_of_nonpos_of_nonneg hp h₂,
      mul_nonpos_of_nonpos_of_nonneg hp (mul_nonneg hv.le h₃)]

end BCHM.Directed
end

/-! Retaining a single marked prime permits a restart even at the upper
endpoint. The nonpositive comparison transports the unique zero centre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {s : Stage U} {v : ℝ} {p : ℕ} [CharP k p] (hp : p.Prime)
include hp

theorem select_replacement (hc : 0 ≤ s.C)
    {δ : ℝ} (hd : 0 < δ) (hctl : δ • s.C ≤ Fraction s.B)
    (hv : 0 < v) (h : Restart s v) {P : Prime s.X} (hP : s.B P = 1) :
    ∃ D : Replacement s P, (δ/2) • s.C ≤ Fraction D.B ∧
      ∃ F, Dlt s.K F ∧ RelLinEq s.π F (D.B+v • s.C) ∧
        (∀ Q, D.B Q = 1 → F Q = 1) ∧ AmpleFraction s.π F := by
  have h0 : s.C P = 0 := by
    have hh := hctl P
    simp only [Fraction,Finsupp.filter_apply,hP,ne_eq,not_true_eq_false,
      ite_false,Finsupp.smul_apply,smul_eq_mul] at hh
    exact le_antisymm (nonpos_of_mul_nonpos_right hh hd) (hc P)
  obtain ⟨W,T,q,a,b,L,G,A,A',hn,hq,hf,hg,he,hsmall,ht,hB,
    ⟨M,N,hm,hn',hle⟩,ha,_,hA,hfrac,htA,_⟩ := h
  let φ : BirationalContraction q :=
    ⟨s.X,s.pair.1.2.1.1,s.π,s.proj,T,hn,a,b,he,fun E hE =>
      by_contra fun hh => hsmall E hh hE⟩
  obtain ⟨E,hE,_⟩ := b.primeOver s.pair.1.2.1.1 P
  let J : Prime W := ⟨_,φ.noExtraction E (by change Order.coheight (b.f E.val) = 1; rw [hE,P.property])⟩
  have hJ : G J = 1 := by rw [← hB E J P rfl hE]; simp [hP,h0]
  obtain ⟨c,hc',hc''⟩ := exists_between (show 0 < min ((1:ℝ)/2) (δ/2/(δ+v)) by positivity)
  have hc₁ := (hc''.trans_le (min_le_left ..)).le
  have hc₂ := (le_div_iff₀ (add_pos hd hv)).mp (hc''.trans_le (min_le_right ..)).le
  obtain ⟨G',hG',hlin,hunits,hlow⟩ := one_unit hp hq hf hg hJ ha hA hfrac hc' hc₁
  obtain ⟨H,hH,_⟩ := transformUnique hg.1.2.1.1 φ G'
  change PullsTo b (s.K+s.B+v • s.C) N at hn'
  rw [add_assoc] at hn'
  obtain ⟨he',M',N',hm',hn'',hle'⟩ := adjust_graph φ hg.1.2.1.1 hm hn' hle hlin hH hB
  have hK := s.pair.1.2.1.2.1
  have hcart := realCartierOfFactorial s.fac (s.K+H)
  have hzero := unique_over φ hG'.1.2 (dlt_unique hp hG' hunits) hK ht
    hcart hm' hn'' hle' (J := E) rfl hE
  have hsub := compare_lc φ hG'.1.2 hK ht hcart hm' hn'' hle'
  have hpos := transform_nonneg φ hH hG'.1.1
  have hpair := dlt_of_unique s.pair hP ⟨hpos,hsub⟩ hzero
  have hbound : (1-c) • (s.B+v • s.C) ≤ H := by
    intro Q
    obtain ⟨E,hE,_⟩ := b.primeOver s.pair.1.2.1.1 Q
    let R : Prime W := ⟨_,φ.noExtraction E (by change Order.coheight (b.f E.val) = 1; rw [hE,Q.property])⟩
    rw [Finsupp.smul_apply,hB E R Q rfl hE,hH E R Q rfl hE]
    exact hlow R
  have hunit (Q) : H Q = 1 ↔ Q = P := by
    constructor
    · intro hQ
      obtain ⟨I,hI,_⟩ := b.primeOver s.pair.1.2.1.1 Q
      let R : Prime W := ⟨_,φ.noExtraction I (by change Order.coheight (b.f I.val) = 1; rw [hI,Q.property])⟩
      have heq := (hunits R).mp ((hH I R Q rfl hI).symm.trans hQ)
      have hie : I = E := (a.primeOver hg.1.2.1.1 J).unique (congrArg Subtype.val heq) rfl
      apply Subtype.ext
      rw [← hI,← hE,hie]
    rintro rfl
    exact (hH E J Q rfl hE).trans ((hunits J).mpr rfl)
  let B' := H-v • s.C
  have hlow' : (1/2 : ℝ) • s.B ≤ B' :=
    one_unit_target s.pair.1.1 hc hd hctl hv hc₂ hbound
  have hleB : B' ≤ H := sub_le_self _ (smul_nonneg hv.le hc)
  have hB' := dlt_lower hpair (realCartierOfFactorial s.fac _)
    ((smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) s.pair.1.1).trans hlow') hleB
  have hunit' (Q) : B' Q = 1 ↔ Q = P := by
    constructor
    · exact fun he => (hunit Q).mp
        (le_antisymm (hsub.bound Q) (he.symm.le.trans (hleB Q)))
    · intro he
      subst Q
      simp [B',h0,(hunit P).mpr rfl]
  have hrel : RelLinEq s.π B' s.B := he'.congrDiff (by unfold B'; abel)
  refine ⟨⟨B',hB',hrel,(hunit' P).mpr rfl,dlt_unique hp hB' hunit'⟩,?_,?_⟩
  · change (δ/2) • s.C ≤ Fraction B'
    intro Q
    by_cases he : Q = P
    · subst Q
      simp [Fraction,h0,(hunit' P).mpr rfl]
    have hne := mt (hunit' Q).mp he
    have h₁ := (hctl.trans (fraction_le s.pair.1.1)) Q
    have h₂ := hlow' Q
    simp only [Fraction,Finsupp.filter_apply,ite_eq_left hne,Finsupp.smul_apply,smul_eq_mul] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  have hfa : (1/2 : ℝ) • A' ≤ Fraction H := by
    intro Q
    obtain ⟨I,hI,_⟩ := b.primeOver s.pair.1.2.1.1 Q
    let R : Prime W := ⟨_,φ.noExtraction I (by change Order.coheight (b.f I.val) = 1; rw [hI,Q.property])⟩
    rw [Finsupp.smul_apply,htA I R Q rfl hI]
    by_cases he : H Q = 1
    · have hR := (hunits R).mp ((hH I R Q rfl hI).symm.trans he)
      have hA0 : A J = 0 := le_antisymm ((hfrac J).trans (by simp [Fraction,hJ])) (ha J)
      simp [Fraction,he,hR,hA0]
    have h₁ := (hfrac.trans (fraction_le hg.1.1)) R
    have h₂ := hlow R
    rw [Fraction,Finsupp.filter_apply,ite_eq_left he,hH I R Q rfl hI,smul_eq_mul]
    rw [Finsupp.smul_apply,smul_eq_mul] at h₂
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hc₁ (show 0 ≤ G R from hg.1.1 R)]
  have htA' : TransformsTo φ ((1/2 : ℝ) • A) ((1/2 : ℝ) • A') := by
    intro E R Q hr hq
    rw [Finsupp.smul_apply,Finsupp.smul_apply,htA E R Q hr hq]
  have hp' : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨F,hF,heF,hret,hamp⟩ := restore_fraction hp φ hq hf hG' s.fac hpair ht
    (C := 0) le_rfl hm' (by rw [add_zero]; exact hn'') hle' (smul_nonneg hp'.le ha)
    (Session5.scaleAmple hA hp') htA' hfa
  refine ⟨F,hF,?_,fun Q hQ => hret Q ((hunit Q).mpr ((hunit' Q).mp hQ)),hamp⟩
  change RelLinEq s.π F (B'+v • s.C)
  rwa [show B'+v • s.C = H by unfold B'; abel]

end BCHM.Directed
end

/-! Apply avoidance to the replacement program and forget all floor
components except the chosen one. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k}
    {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (r : Run U) (hr : InScope p (r.s 0).X)
include hp hr

theorem avoid_one (hc : r.Controlled) {u : ℝ} (hu : 0 < u)
    (hlim : Tendsto r.u atTop (𝓝 u)) (h : Restart (r.s 0) u)
    (P : (i : ℕ) → Prime (r.s i).X) (hP : ∀ i, (r.s i).B (P i) = 1)
    (htr : ∀ i, preceding (r.w i) (P (i+1)) = P i) : AvoidsTrack r P := by
  obtain ⟨hC,δ,hδ,hctl⟩ := hc
  obtain ⟨D,hD,F,hF,he,hretain,hamp⟩ := select_replacement hp hC hδ hctl hu h (hP 0)
  let nextD := fun i (B : Replacement (r.s i) (P i)) =>
    next_replacement (r.w i) (r.pos i) (hP (i+1)) (htr i) B
  let G : (i : ℕ) → Replacement (r.s i) (P i) :=
    Nat.rec (motive := fun i => Replacement (r.s i) (P i)) D
      (fun i B => (nextD i B).choose)
  have hG (i : ℕ) : SameTransform (r.w i).a (r.w i).b (G i).B (G (i+1)).B :=
    (nextD i (G i)).choose_spec
  let R : Run U := {
    s := fun i => altered (r.s i) (G i).B (G i).pair
    u := r.u
    pos := r.pos
    mono := r.mono
    w := fun i => alteredWall (r.w i) (G i).pair (G (i+1)).pair
      (G i).rel (G (i+1)).rel (hG i) }
  have hctrl : R.Controlled := ⟨hC,δ/2,half_pos hδ,hD⟩
  have havo := directedRepresentative hp R hr hctrl u hlim F hF he hretain hamp
  have hmem (i : ℕ) (x) (hx : x ∈ (P i).locus) : x ∈ FloorLocus (R.s i).B :=
    Set.mem_iUnion₂.mpr ⟨P i,(G i).unit,hx⟩
  exact havo.mono fun i hi => ⟨fun x hx => hi.1 x (hmem i x hx),
    fun x hx => hi.2 x (hmem (i+1) x hx)⟩

theorem avoid_restart (hc : r.Controlled) (v : ℝ) (hv : r.u 0 ≤ v)
    (h : Restart (r.s 0) v) : ∀ᶠ i in atTop, (r.w i).Avoids := by
  obtain ⟨u,hu,hle,hlim⟩ := limitExists hp r hr.inRange
  rcases (hle 0 |>.trans hv).eq_or_lt with he|hlt
  · subst u
    exact avoids_of_tracks r (avoid_one hp r hr hc ((r.pos 0).trans_le hv) hlim h)
  obtain ⟨D,hd,he,hf,ha⟩ := restart_before hp (r.s 0) hc.1 hu hlt h
  exact directedRepresentative hp r hr hc u hlim D hd he hf ha

end BCHM.Directed
end
