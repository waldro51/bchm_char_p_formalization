module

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

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1 Graphs
variable {k : Type u} [Field k] [IsAlgClosed k] {X W T : Variety k} {K B : Divisor X}

def UniqueZero (K B : Divisor X) (P : Prime X) : Prop :=
  ∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T),
    LogDiscrepancy a K B E 0 → a.f E.val = P.val

variable {p : ℕ} [CharP k p] (hp : p.Prime)
include hp

private theorem snc_unique (h : SubPair K B) (hs : ∀ x, SNCAt B x)
    (hb : ∀ P, B P ≤ 1) {P : Prime X} (hu : ∀ Q, B Q = 1 ↔ Q = P) :
    UniqueZero K B P := by
  let H := B.mapRange (fun b => if b = 0 then (0:ℝ) else 1) (by simp)
  obtain ⟨t,ht,hup⟩ := upperPerturbation B H
  let b := min t 1
  have hgap (Q) (hQ : B Q ≠ 0) (hne : Q ≠ P) : b ≤ 1-B Q := by
    have hh := hup Q (lt_of_le_of_ne (hb Q) (mt (hu Q).mp hne))
    have h₁ : H Q = 1 := ite_eq_right hQ
    rw [h₁,mul_one] at hh
    exact (min_le_left ..).trans (by linarith only [hh])
  have hwgt : SeparatedWeights B 0 b := by
    refine ⟨fun Q => sub_nonneg.mpr (hb Q),fun Q R hne hQ hR _ => ?_⟩
    by_cases he : Q = P
    · subst Q
      exact Or.inr (hgap R hR (Ne.symm hne))
    exact Or.inl (hgap Q hQ he)
  intro W hw a E he
  by_cases hex : Exceptional a E
  · have hlow := lowBound hp h hs hw hex he le_rfl zero_le_one (min_le_right ..) hwgt
    rw [add_zero] at hlow
    exact ((lt_min ht zero_lt_one).not_ge hlow).elim
  let Q : Prime X := ⟨_,not_not.mp hex⟩
  obtain ⟨L,_,hl,hc⟩ := he
  obtain ⟨D,hD,_,hp⟩ := pullbackExists h.1 hw a _ h.2.2
  have he := hc.unique (hD E) h.1
  rw [hl Q E rfl,hp Q E rfl,Finsupp.add_apply] at he
  exact congrArg Subtype.val ((hu Q).mp (by linarith only [he]))

theorem dlt_unique (h : Dlt K B) {P : Prime X} (hu : ∀ Q, B Q = 1 ↔ Q = P) :
    UniqueZero K B P := by
  have hfrac : 0 ≤ Fraction B := by
    intro Q
    by_cases he : B Q = 1
    · simp [Fraction,he]
    simpa [Fraction,he] using h.1.1 Q
  obtain ⟨W,a,L,G,hLG,hl,hg,hs,hb,hfloor,_⟩ :=
    resolve_dlt_pencil hp h 0 Session1.realZero le_rfl hfrac
  obtain ⟨J,hJ,huniq⟩ := a.primeOver h.1.2.1.1 P
  have hu' (Q) : G Q = 1 ↔ Q = J := by
    constructor
    · intro hQ
      obtain ⟨R,hR,h⟩ := hfloor Q hQ
      exact huniq Q (h.trans (congrArg Subtype.val ((hu R).mp hR)))
    · intro hq
      subst Q
      have he := pullPush a h.1.2.1.1 hLG.1 h.1.2.1.2.2 hg P J hJ
      rw [Finsupp.add_apply,Finsupp.add_apply,hl P J hJ] at he
      exact (add_left_cancel he).trans ((hu P).mpr rfl)
  have hz := snc_unique hp hLG hs hb hu'
  intro T ht b E hd
  obtain ⟨R,r,s,hr,he⟩ := commonModel h.1.2.1.1 a b
  obtain ⟨F,hF⟩ := (s.primeOver ht E).exists
  let v : Place X := ⟨T,ht,b,E⟩
  have hlog := (crepantDiscrepancy a r (composeModification s b) he hr K B L G
    h.1.2.1 hLG hl hg F 0).mpr (discrepancyOver h.1.2.1 (v := v) hd s hr F hF)
  rw [← hF,← Scheme.Hom.comp_apply,← he,Scheme.Hom.comp_apply,hz R hr r F hlog,hJ]

end BCHM.Directed
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W T U : Variety k}
    {K B G : Divisor X} {π : X.S ⟶ U.S} {P : Prime X}

theorem dlt_of_unique (h : Dlt K B) (hP : B P = 1)
    (hg : LC K G) (hu : UniqueZero K G P) : Dlt K G := by
  obtain ⟨hb,V,hV,hzero⟩ := h
  let F := G.filter fun Q => B Q = 0
  let A : X.S.Opens := ⟨(support F)ᶜ,(supportClosed F).isOpen_compl⟩
  have hm : P.val ∈ V := by
    apply hzero X hb.2.1.1 (.identity X) P
    refine ⟨K,hb.2.1.2.1,fun Q R hh => congrArg K (Subtype.ext hh),?_⟩
    obtain ⟨d,hd,_⟩ := pullbackCoeffUnique hb.2.1.1 hb.2.1.1 (.identity X) P _ hb.2.1.2.2
    rw [identityCoeff _ _ hd] at hd
    simpa [hP,add_comm] using hd
  have hm' : P.val ∈ A := by
    intro hh
    obtain ⟨Q,hQ,hPQ⟩ := Set.mem_iUnion₂.mp hh
    have he : P = Q := by
      have hpq : P.val ≤ Q.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hPQ)
      apply Subtype.ext
      by_contra hn
      have hnqp : ¬ Q.val ≤ P.val := fun hqp => hn
        (inseparable_iff_eq.mp ((Scheme.le_iff_specializes.mp hqp).antisymm (Scheme.le_iff_specializes.mp hpq)))
      have hlt := Order.coheight_strictAnti (lt_of_le_not_ge hpq hnqp)
        (show Order.coheight Q.val < ⊤ by rw [Q.property]; exact WithTop.coe_lt_top 1)
      rw [P.property,Q.property] at hlt
      exact (lt_irrefl _ hlt)
    subst Q
    exact Finsupp.mem_support_iff.mp hQ (by simp [F,hP])
  refine ⟨hg,V ⊓ A,?_,fun T ht a E hd => by rw [hu T ht a E hd]; exact ⟨hm,hm'⟩⟩
  intro x hx
  have hs := snc_away_add x (hV x hx.1) (show x ∉ support F from hx.2) 1
  rw [one_smul] at hs
  refine snc_of_subset G (B+F) ?_ x hs
  intro Q hQ
  by_cases he : B Q = 0 <;> simp [F,he,hQ]

theorem unique_over (φ : BirationalContraction π)
    (h : SubLC K B) (hu : UniqueZero K B P)
    {L H : Divisor φ.Y} (hl : IsCanonical L) (ht : TransformsTo φ K L)
    (hg : RCartier (L+H)) {M N : Divisor φ.W} (hm : PullsTo φ.a (K+B) M)
    (hn : PullsTo φ.b (L+H) N) (hle : N ≤ M)
    {Q : Prime φ.Y} {J : Prime φ.W} (ha : φ.a.f J.val = P.val)
    (hb : φ.b.f J.val = Q.val) : UniqueZero L H Q := by
  have hx := h.1.1
  obtain ⟨D,⟨hD,hDa⟩,_⟩ := canonicalLift φ.a hx φ.normalW K h.1.2.1
  have hDb : PushesTo φ.b D L := by
    intro P E hE
    let R : Prime X := ⟨_,φ.noExtraction E (by rw [hE]; exact P.property)⟩
    exact (hDa R E rfl).trans (ht E R P rfl hE).symm
  have hM := pullRCartier φ.a hx φ.normalW h.1.2.2 hm
  have hN := pullRCartier φ.b φ.normal φ.normalW hg hn
  have hsub (A : Divisor φ.W) (hd : RCartier A) : SubPair D (A-D) :=
    ⟨φ.normalW,hD,by simpa using hd⟩
  have hL : SubPair L H := ⟨φ.normal,hl,hg⟩
  intro T hT a E hlog
  let v : Place φ.Y := ⟨T,hT,a,E⟩
  obtain ⟨R,r,s,hr,he⟩ := commonModel φ.normal φ.b a
  obtain ⟨F,hF⟩ := (s.primeOver hT E).exists
  obtain ⟨A,hA,hp,hc⟩ := (crepantDiscrepancy φ.b r (composeModification s a) he hr L H D _
    hL (hsub N hN) hDb (by simpa using hn) F 0).mpr
      (discrepancyOver hL (v := v) hlog s hr F hF)
  obtain ⟨x,hx',_⟩ := pullbackCoeffUnique φ.normalW hr r F (M-N) (realSub hM hN)
  have hnon := hx'.nonneg φ.normalW (sub_nonneg.mpr hle)
  have hlog' : LogDiscrepancy (composeModification r φ.a) K B F (-x) := by
    refine (crepantDiscrepancy φ.a r _ rfl hr K B D _ h.1 (hsub M hM)
      hDa (by simpa using hm) F _).mp ⟨A,hA,hp,?_⟩
    rw [add_sub_cancel,sub_neg_eq_add]
    rw [add_sub_cancel,sub_zero] at hc
    simpa only [one_smul,add_sub_cancel,one_mul] using hc.add_smul hx' 1
  obtain ⟨d,hd,hpos⟩ := h.2 R hr (composeModification r φ.a) F
  have h0 : -x = 0 := le_antisymm (neg_nonpos.mpr hnon)
    (hpos.trans_eq (discrepancyUnique h.1 hr hd hlog'))
  have hmark : φ.a.f (r.f F.val) = P.val :=
    hu R hr (composeModification r φ.a) F (h0 ▸ hlog')
  let J' : Prime φ.W := ⟨_,Resolution.coheight_one φ.a hx (r.f F.val) (by rw [hmark,P.property])⟩
  have hJJ : J' = J := (φ.a.primeOver hx P).unique hmark ha
  rw [← hF,← Scheme.Hom.comp_apply,← he,Scheme.Hom.comp_apply,
    show r.f F.val = J.val from congrArg Subtype.val hJJ,hb]

end BCHM.Directed
end

/-! Index the unit primes on both sides of each wall by their unique
ancestors on the first model. To prove eventual avoidance, it suffices
to prove it separately for every prime surviving for the whole run. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Directed
variable {k : Type u} [Field k] {U : Variety k} {s t : Stage U} {v : ℝ} (w : Wall s t v)

def overPrime (Q : Prime t.X) : Prime w.W :=
  (w.b.primeOver t.pair.1.2.1.1 Q).choose

theorem overPrime_eq (Q : Prime t.X) : w.b.f (overPrime w Q).val = Q.val :=
  (w.b.primeOver t.pair.1.2.1.1 Q).choose_spec.1

def preceding (Q : Prime t.X) : Prime s.X :=
  ⟨_,(wallMark w).noExtraction (overPrime w Q) (by
    change Order.coheight (w.b.f (overPrime w Q).val) = 1
    rw [overPrime_eq,Q.property])⟩

theorem preceding_injective : Function.Injective (preceding w) := by
  intro Q R he
  have heq : overPrime w Q = overPrime w R :=
    (w.a.primeOver s.pair.1.2.1.1 (preceding w R)).unique
      (congrArg Subtype.val he) rfl
  apply Subtype.ext
  rw [← overPrime_eq w Q,← overPrime_eq w R,heq]

theorem preceding_coeff (Q : Prime t.X) : t.B Q = s.B (preceding w Q) :=
  w.boundary _ _ _ rfl (overPrime_eq w Q)

variable (r : Run U)
def ancestor : (i : ℕ) → Prime (r.s i).X → Prime (r.s 0).X
  | 0 => id
  | i+1 => fun Q => ancestor i (preceding (r.w i) Q)

private theorem ancestor_injective (i : ℕ) : Function.Injective (ancestor r i) := by
  induction i with
  | zero => exact Function.injective_id
  | succ i ih => exact ih.comp (preceding_injective (r.w i))

private theorem ancestor_coeff (i : ℕ) (Q : Prime (r.s i).X) :
    (r.s i).B Q = (r.s 0).B (ancestor r i Q) := by
  induction i with
  | zero => rfl
  | succ i ih => exact (preceding_coeff (r.w i) Q).trans (ih _)

def AvoidsTrack (P : (i : ℕ) → Prime (r.s i).X) : Prop :=
  ∀ᶠ i in atTop, (∀ x ∈ (P i).locus, IsoAt (r.w i).f.f ((r.w i).f.f x)) ∧
    (∀ x ∈ (P (i+1)).locus, IsoAt (r.w i).g.f ((r.w i).g.f x))

theorem avoids_of_tracks
    (h : ∀ P : (i : ℕ) → Prime (r.s i).X, (∀ i, (r.s i).B (P i) = 1) →
      (∀ i, preceding (r.w i) (P (i+1)) = P i) → AvoidsTrack r P) :
    ∀ᶠ i in atTop, (r.w i).Avoids := by
  let S := (r.s 0).B.support.filter (fun P => (r.s 0).B P = 1)
  have ha : ∀ᶠ i in atTop, ∀ P ∈ S,
      (∀ Q, ancestor r i Q = P → ∀ x ∈ Q.locus, IsoAt (r.w i).f.f ((r.w i).f.f x)) ∧
      (∀ Q, ancestor r (i+1) Q = P → ∀ x ∈ Q.locus, IsoAt (r.w i).g.f ((r.w i).g.f x)) := by
    refine (eventually_all_finset S).mpr fun P hP => ?_
    by_cases hall : ∀ i, ∃ Q, ancestor r i Q = P
    · choose Q hQ using hall
      have he (i) : (r.s i).B (Q i) = 1 := by
        rw [ancestor_coeff,hQ]
        exact (Finset.mem_filter.mp hP).2
      have hc (i) : preceding (r.w i) (Q (i+1)) = Q i :=
        ancestor_injective r i ((hQ (i+1)).trans (hQ i).symm)
      have hz := h Q he hc
      unfold AvoidsTrack at hz
      filter_upwards [hz] with i hi
      refine ⟨fun R hR => ?_,fun R hR => ?_⟩
      · rw [ancestor_injective r i (hR.trans (hQ i).symm)]
        exact hi.1
      · rw [ancestor_injective r (i+1) (hR.trans (hQ (i+1)).symm)]
        exact hi.2
    · push Not at hall
      obtain ⟨j,hj⟩ := hall
      have hn (m : ℕ) (hm : j ≤ m) : ∀ Q, ancestor r m Q ≠ P := by
        induction m,hm using Nat.le_induction with
        | base => exact hj
        | succ m _ ih => exact fun Q => ih (preceding (r.w m) Q)
      filter_upwards [eventually_ge_atTop j] with i hi
      exact ⟨fun Q hQ => (hn i hi Q hQ).elim,fun Q hQ => (hn (i+1) (by omega) Q hQ).elim⟩
  have hmem (i) (Q : Prime (r.s i).X) (hQ : (r.s i).B Q = 1) : ancestor r i Q ∈ S := by
    have hh := (ancestor_coeff r i Q).symm.trans hQ
    exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (hh.trans_ne one_ne_zero),hh⟩
  filter_upwards [ha] with i hi
  constructor
  · intro x hx
    obtain ⟨Q,hQ,hx⟩ := Set.mem_iUnion₂.mp hx
    exact (hi _ (hmem _ Q hQ)).1 Q rfl x hx
  intro x hx
  obtain ⟨Q,hQ,hx⟩ := Set.mem_iUnion₂.mp hx
  exact (hi _ (hmem _ Q hQ)).2 Q rfl x hx

end BCHM.Directed
end

/-! Changing a boundary by a real sum of base twists on an entire
program. The same twist descends to the common target of each wall. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1

variable {k : Type u} [Field k] {U X Y : Variety k}
    {s t : Stage U} {v : ℝ} (w : Wall s t v)

theorem change_descends {B : Divisor s.X} {G : Divisor t.X}
    (he : RelLinEq s.π B s.B) (ht : SameTransform w.a w.b B G) :
    ∃ H, Restricts w.f.f H (s.K+B+v • s.C) ∧ Restricts w.g.f H (t.K+G+v • t.C) := by
  have hx := s.pair.1.2.1.1
  have hy := t.pair.1.2.1.1
  rw [← w.left] at he
  obtain ⟨n,c,A,ha,hA⟩ := he
  choose H hH hpull using fun i => Session5.downTwist w.f w.cf.2.1 hx (π := w.q) (ha i)
  let J := ∑ i, c i • H i
  have hJ : RCartier J := ⟨n,c,H,fun i => (hH i).1,rfl⟩
  have hL : PullsTo w.f J (B-s.B) := by rw [hA]; exact Session5.sumPull _ _ hpull
  have hR : PullsTo w.g J (G-t.B) := by
    obtain ⟨A',hA',_,hA''⟩ := pullbackExists w.cg.2.1 hy w.g J hJ
    suffices A' = G-t.B by rwa [← this]
    apply Finsupp.ext
    intro Q
    obtain ⟨E,hE,_⟩ := w.b.primeOver hy Q
    have hq : w.f.f (w.a.f E.val) = w.g.f Q.val := by
      rw [← Scheme.Hom.comp_apply,w.comm,Scheme.Hom.comp_apply,hE]
    let P : Prime s.X := ⟨_,Resolution.coheight_one w.f w.cf.2.1 _ (by rw [hq]; exact w.small Q)⟩
    let R : Prime w.Z := ⟨_,w.small Q⟩
    rw [hA'' R Q rfl,← pullPush w.f w.cf.2.1 hx hJ hL R P hq,
      Finsupp.sub_apply,Finsupp.sub_apply,ht E P Q rfl hE,w.boundary E P Q rfl hE]
  obtain ⟨D,hD,hD'⟩ := w.descent
  refine ⟨D+J,?_,?_⟩
  · have h := restrictLinear hD (restrictsOfPull w.f w.cf.2.1 hx hJ hL) 1
    rw [one_smul,one_smul] at h
    rwa [show s.D+v • s.C+(B-s.B) = s.K+B+v • s.C by unfold Stage.D; abel] at h
  · have h := restrictLinear hD' (restrictsOfPull w.g w.cg.2.1 hy hJ hR) 1
    rw [one_smul,one_smul] at h
    rwa [show t.D+v • t.C+(G-t.B) = t.K+G+v • t.C by unfold Stage.D; abel] at h

variable [IsAlgClosed k]

theorem ample_change {π : X.S ⟶ U.S} {q : Y.S ⟶ U.S} {D G : Divisor X}
    (hπ : ProjectiveOver π) (hx : IsNormal X.S) (hf : QFactorial X)
    (a : Modification X Y) (h : a.f ≫ q = π) (ha : Ample a.f D)
    (he : RelLinEq π G D) : Ample a.f G := by
  have hg := realCartierOfFactorial hf G
  have hd := ampleReal ha
  have hnum := numericalOfLinear π hπ hx G D he
  have hn (C : Curve X) (hv : C.Vertical a.f) : degree C G = degree C D := by
    apply degree_eq hx hg hd hnum
    rw [← h]
    exact fun x y => congrArg q (hv x y)
  apply (ampleConeCriterion _ a.projective hx _ hg).mpr
  intro α hα hnz
  rw [cone_eq hg hd hn hα]
  exact (ampleConeCriterion _ a.projective hx _ hd).mp ha α hα hnz

theorem nef_change {B : Divisor s.X} (he : RelLinEq s.π B s.B)
    (hn : Nef s.π (s.D+v • s.C)) : Nef s.π (s.K+B+v • s.C) := by
  have hx := s.pair.1.2.1.1
  have hd := realCartierOfFactorial s.fac (s.K+B+v • s.C)
  have he' : RelLinEq s.π (s.K+B+v • s.C) (s.D+v • s.C) :=
    he.congrDiff (by unfold Stage.D; abel)
  apply (nefCurveCriterion _ s.proj hx _ hd).mpr
  intro C hv
  rw [degree_eq hx hd hn.1 (numericalOfLinear _ s.proj hx _ _ he') hv]
  exact (nefCurveCriterion _ s.proj hx _ hn.1).mp hn C hv

def altered (s : Stage U) (D : Divisor s.X) (h : Dlt s.K D) : Stage U :=
  {s with B := D, pair := h}

def alteredWall {B : Divisor s.X} {G : Divisor t.X} (hb : Dlt s.K B) (hg : Dlt t.K G)
    (he : RelLinEq s.π B s.B) (he' : RelLinEq t.π G t.B)
    (ht : SameTransform w.a w.b B G) :
    Wall (altered s B hb) (altered t G hg) v := {
  w with
  neg := ample_change s.proj s.pair.1.2.1.1 s.fac w.f w.left w.neg
    (RelLinEq.congrDiff (RelLinEq.symm he) (by change -(s.K+B) - -(s.K+s.B) = _; abel))
  pos := ample_change t.proj t.pair.1.2.1.1 t.fac w.g w.right w.pos
    (RelLinEq.congrDiff he' (by change t.K+G-(t.K+t.B) = _; abel))
  boundary := ht
  nef := nef_change (s := s) (B := B) he w.nef
  descent := change_descends w he ht }

end BCHM.Directed
end

/-! On the restart source one can keep a single marked unit prime,
decrease the other unit coefficients and preserve a uniform proportion
of the original boundary. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {K B A : Divisor X} {π : X.S ⟶ U.S} {P : Prime X}

theorem fraction_le (h : 0 ≤ B) : Fraction B ≤ B := by
  intro Q
  by_cases he : B Q = 1
  · simp [Fraction,he]
  simp [Fraction,he]

theorem one_unit {p : ℕ} [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π) (hf : QFactorial X) (h : Dlt K B) (hu : B P = 1)
    (ha : 0 ≤ A) (hA : Ample π A) (hfrac : A ≤ Fraction B)
    {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2) :
    ∃ G, Dlt K G ∧ RelLinEq π G B ∧ (∀ Q, G Q = 1 ↔ Q = P) ∧
      (1-c) • B ≤ G := by
  let R := B-P.divisor
  have hR (Q) : 0 ≤ R Q ∧ R Q ≤ B Q := by
    by_cases he : P = Q
    · subst Q
      simp [R,Prime.divisor,hu]
    simpa [R,Prime.divisor,he] using h.1.1 Q
  have hx := h.1.2.1.1
  obtain ⟨d,hd,hopen⟩ := ampleOpen _ hπ hx _ _ hA (realCartierOfFactorial hf R)
  obtain ⟨ε,hε,he⟩ := exists_between (lt_min hd one_pos)
  let H := A+ε • R
  have hamp : Ample π H := hopen ε (by rw [abs_of_pos hε]; exact he.trans_le (min_le_left ..))
  have hsmall := (he.trans_le (min_le_right ..)).le
  obtain ⟨F,hF,hlin,_,_,hpert⟩ := Dilution.dltPerturbation hp π hπ K B H h
    (semiample_of_ample hx _ hamp) 1 one_pos
  let t := c/2
  have ht : 0 < t := half_pos hc
  have htu : t ≤ 1 := by unfold t; linarith
  obtain ⟨htd,_,htfloor⟩ := hpert t ht.le (by simpa using htu)
  let G := B + t • F - t • H
  have hlow : (1-c) • B ≤ G := by
    intro Q
    have h₁ := (hfrac.trans (fraction_le h.1.1)) Q
    have h₂ := (mul_le_of_le_one_left (hR Q).1 hsmall).trans (hR Q).2
    have h₃ : 0 ≤ F Q := hF Q
    simp only [G,H,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    unfold t
    linarith only [mul_le_mul_of_nonneg_left h₁ hc.le,
      mul_le_mul_of_nonneg_left h₂ hc.le,mul_nonneg hc.le h₃]
  have hA0 : A P = 0 := le_antisymm ((hfrac P).trans (by simp [Fraction,hu])) (ha P)
  have hle : G ≤ B+t • F := sub_le_self _ (smul_nonneg ht.le
    (add_nonneg ha (smul_nonneg hε.le (show 0 ≤ R from fun Q => (hR Q).1))))
  have hG : 0 ≤ G := (smul_nonneg (by linarith : (0:ℝ) ≤ 1-c) h.1.1).trans hlow
  refine ⟨G,dlt_lower htd (realCartierOfFactorial hf _) hG hle,
    (hlin.smul t).congrDiff (by dsimp [G]; abel),fun Q => ?_,hlow⟩
  constructor
  · intro hQ
    have htop := le_antisymm (htd.1.2.bound Q) (hQ.symm.le.trans (hle Q))
    have hb := (htfloor Q).mp htop
    by_contra hn
    have hr : R Q = 1 := by simp [R,Prime.divisor,Ne.symm hn,hb]
    have hH : 0 < H Q := by
      simp only [H,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hr,mul_one]
      exact add_pos_of_nonneg_of_pos (ha Q) hε
    simp only [G,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,htop] at hQ
    linarith only [hQ,mul_pos ht hH]
  rintro rfl
  have hh : H Q = 0 := by simp [H,hA0,R,Prime.divisor,hu]
  simpa only [G,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,hh,mul_zero,sub_zero]
    using (htfloor Q).mpr hu

end BCHM.Directed
end

