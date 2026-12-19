module

public import BCHM.Session4.Places
public import BCHM.Session5.DesRestriction
public import BCHM.Session5.MovThreshold
import BCHM.Bridge
import BCHM.Session2.DilutionDescent
import BCHM.Session2.DilutionRegular
import BCHM.Session4.ExPullback
import BCHM.Session4.NonLocus
import BCHM.Session5.DesModels
import BCHM.Session5.Twists
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! A sufficiently small increase by an effective divisor away from the
chosen centre preserves uniqueness of the log canonical place. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}

lemma equalCentre (hx : IsNormal X.S) (v w : Place X)
    (h : ∀ t, v.value t = w.value t) : v.center = w.center := by
  obtain ⟨W,a,b,hw,he⟩ := commonModel hx v.a w.a
  obtain ⟨E,hE,_⟩ := b.primeOver w.normal w.E
  have ha : a.f E.val = v.E.val := by
    refine Session4.centreOfEqualOrder v.normal ⟨W,hw,a,E⟩ v.E ?_
    intro t
    obtain ⟨u,rfl⟩ := v.a.pull.surjective t
    change ord E (a.pull (v.a.pull u)) = ord v.E (v.a.pull u)
    rw [v.a.pull_comp a (chainMod b w.a) he]
    change ord E ((chainMod b w.a).pull u) = v.value u
    rw [h,← w.a.pull_comp b (chainMod b w.a) rfl]
    exact b.ord_pull w.normal hw E w.E hE _
  change v.a.f v.E.val = w.a.f w.E.val
  rw [← ha,← hE,← Scheme.Hom.comp_apply,he,Scheme.Hom.comp_apply]

lemma pullAway (a : Modification W X) (E : Prime W) {D : Divisor X}
    (h : a.f E.val ∉ support D) : PullbackCoeff a D E 0 := by
  have hc : IsClosed (support D) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨⟨(support D)ᶜ,hc.isOpen_compl⟩,0,Fin.elim0,Fin.elim0,h,fun i => Fin.elim0 i,
    fun P hp => ?_,by simp⟩
  simp only [Finset.univ_eq_empty,Finset.sum_empty]
  by_contra hn
  exact hp (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,subset_closure rfl⟩)

set_option maxHeartbeats 1200000 in
theorem onlySmall {p : ℕ} [CharP k p] (hp : p.Prime) (hq : QFactorial X)
    {K B H : Divisor X} {v : Place X} (h : BPF.OnlyPlace K B v)
    (he : 0 ≤ H) (ho : v.center ∉ support H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t ≤ ε → BPF.OnlyPlace K (B+t • H) v := by
  have hpair := h.1.2.1
  have hx := hpair.1
  have hr := realCartierOfFactorial hq
  obtain ⟨W,a,L,G,A,hw,hL,hk,hg,ha,hs⟩ := Session3.resolvePencil hp hpair _ (hr H)
  have hW : ∀ D : Divisor W, RCartier D :=
    Dilution.realCartierOnRegular hw (fun x => (hs 0 x).1)
  have hbase := (Dilution.subLcCrepant a hpair
    (show SubPair L G from ⟨hw,hL,hW _⟩) hk hg).mp h.1.2
  have hzero (P : Prime W) (hP : G P = 1) : A P = 0 := by
    let w : Place X := ⟨W,hw,a,P⟩
    have hd : LogDiscrepancy a K B P 0 := by
      refine ⟨L,hL,hk,?_⟩
      have hh := hg P
      rw [Finsupp.add_apply,hP,add_comm (L P)] at hh
      rwa [sub_zero]
    have heq := equalCentre hx v w (h.2.2 w hd)
    have hmiss : w.center ∉ support H := heq ▸ ho
    exact (ha P).unique (pullAway a P hmiss) hx
  obtain ⟨ε,hε,hbound⟩ := Session3.upperPerturbation G A
  have hA := effectivePullback a hx hw _ _ (hr H) he ha
  have hl (t : ℝ) (ht : t ≤ ε) : SubLC K (B+t • H) := by
    have hG : SubPair L (G+t • A) := ⟨hw,hL,hW _⟩
    have hpull : PullsTo a (K+(B+t • H)) (L+(G+t • A)) := by
      simpa only [add_assoc] using pullbackLinear a _ _ _ _ hg ha t
    apply (Dilution.subLcCrepant a ⟨hx,hpair.2.1,hr _⟩ hG hk hpull).mpr
    apply (sncSubLC _ _ hG (hs t)).mpr
    intro P
    change G P + t * A P ≤ 1
    rcases (hbase.bound P).eq_or_lt with hP|hP
    · rw [hzero P hP,mul_zero,add_zero,hP]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (hA P))).trans (hbound P hP).le
  refine ⟨ε/2,half_pos hε,fun t ht ht' => ⟨⟨add_nonneg h.1.1 (smul_nonneg ht he),
    hl t (by linarith)⟩,?_,fun w hw => ?_⟩⟩
  · obtain ⟨M,hM,hm,hd⟩ := h.2.1
    refine ⟨M,hM,hm,?_⟩
    simpa only [add_assoc,mul_zero,add_zero] using hd.add_smul (pullAway v.a v.E ho) t
  · have hl' : SubLC K (B+(2:ℝ) • (t • H)) := by
      rw [smul_smul]
      exact hl _ (by linarith)
    exact h.2.2 w (lcInterior hx hr (smul_nonneg ht he) hl' w.T w.normal w.a w.E hw)

end BCHM.NV.MovingPlace
end

/-! An effective discrepancy comparison transfers uniqueness whenever the
coefficient of the distinguished place is unchanged. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W : Variety k}

lemma largerPlace {K B D : Divisor X} (h : SubLC K B) (hle : D ≤ B)
    (a : Modification W X) (hw : IsNormal W.S) (E : Prime W)
    (hd : LogDiscrepancy a K D E 0) : LogDiscrepancy a K B E 0 := by
  obtain ⟨d,⟨M,hM,hm,hc⟩,hd'⟩ := h.2 W hw a E
  obtain ⟨L,hL,hl,hd⟩ := hd
  have hh : M = L := (canonicalLift a h.1.1 hw K h.1.2.1).unique ⟨hM,hm⟩ ⟨hL,hl⟩
  subst M
  have hle' := (hc.add_smul hd (-1)).nonneg h.1.1
    (by rw [neg_one_smul,← sub_eq_add_neg,sub_nonneg]; exact add_le_add le_rfl hle)
  have h0 : d = 0 := by linarith
  exact ⟨L,hL,hl,h0 ▸ hc⟩

set_option maxHeartbeats 1500000 in
lemma moveOnly (a : Modification W X) (b : Modification W Y) (hw : IsNormal W.S)
    {K B : Divisor X} {K' B' : Divisor Y} (E : Prime W)
    (h : BPF.OnlyPlace K B ⟨W,hw,a,E⟩) (h' : SubPair K' B') (he : 0 ≤ B')
    {L G H : Divisor W} (hL : IsCanonical L) (ha : PushesTo a L K) (hb : PushesTo b L K')
    (hg : PullsTo a (K+B) (L+G)) (hh : PullsTo b (K'+B') (L+H))
    (hle : H ≤ G) (hE : H E = G E) : BPF.OnlyPlace K' B' ⟨W,hw,b,E⟩ := by
  have hp := h.1.2.1
  have hpair : SubPair L G :=
    ⟨hw,hL,Session4.pullRCartier a hp.1 hw hp.2.2 hg⟩
  have hpair' : SubPair L H :=
    ⟨hw,hL,Session4.pullRCartier b h'.1 hw h'.2.2 hh⟩
  have hlc := (Dilution.subLcCrepant a hp hpair ha hg).mp h.1.2
  refine ⟨⟨he,(Dilution.subLcCrepant b h' hpair' hb hh).mpr (lcLe hpair' hlc hle)⟩,
    ⟨L,hL,hb,?_⟩,fun v hd z => ?_⟩
  · obtain ⟨M,hM,hm,hc⟩ := h.2.1
    have heq : M = L := (canonicalLift a hp.1 hw K hp.2.1).unique ⟨hM,hm⟩ ⟨hL,ha⟩
    subst M
    have eq := (hg E).unique hc hp.1
    have hh' := hh E
    rw [Finsupp.add_apply,hE,← Finsupp.add_apply,eq] at hh'
    exact hh'
  obtain ⟨T,r,s,ht,hcomm⟩ := commonModel h'.1 b v.a
  obtain ⟨F,hF,_⟩ := s.primeOver v.normal v.E
  have hd' : LogDiscrepancy r L H F 0 :=
    (crepantDiscrepancy b r (chainMod s v.a) hcomm ht K' B' L H h' hpair' hb hh F 0).mpr
      (Session4.discrepancyOver h' hd s ht F hF)
  have hd'' := (crepantDiscrepancy a r (chainMod r a) rfl ht K B L G hp hpair ha hg F 0).mp
    (largerPlace hlc hle r ht F hd')
  obtain ⟨u,hu⟩ := a.pull.surjective (b.pull z)
  have eq := h.2.2 ⟨T,ht,chainMod r a,F⟩ hd'' u
  change ord E (a.pull u) = ord F (r.pull (a.pull u)) at eq
  change ord E (b.pull z) = ord v.E (v.a.pull z)
  rw [hu,b.pull_comp r (chainMod s v.a) hcomm] at eq
  exact eq.trans (s.ord_pull v.normal ht F v.E hF (v.a.pull z))

end BCHM.NV.MovingPlace
end

/-! Transfer along an ordered pair of adjoints in compatible frames. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}

lemma transformsLe (φ : BirationalContraction π) {A B : Divisor X}
    {C D : Divisor φ.Y} (ha : TransformsTo φ A C) (hb : TransformsTo φ B D) (hle : A ≤ B) :
    C ≤ D := by
  intro Q
  obtain ⟨E,hE,_⟩ := φ.b.primeOver φ.normal Q
  let F : Prime X := ⟨_,φ.noExtraction E (by rw [hE,Q.property])⟩
  rw [ha E F Q rfl hE,hb E F Q rfl hE]
  exact hle F

set_option maxHeartbeats 1200000 in
lemma moveAdjoint (φ : BirationalContraction π) (hq : QFactorial φ.Y)
    {K B D : Divisor X} {K' B' D' : Divisor φ.Y} (E : Prime φ.W)
    (h : BPF.OnlyPlace K B ⟨φ.W,φ.normalW,φ.a,E⟩)
    (hK : IsCanonical K') (hk : TransformsTo φ K K')
    (hb : TransformsTo φ B B') (hd : TransformsTo φ D D')
    (he : RelLinEq π (K+B) D) {G H : Divisor φ.W}
    (hg : PullsTo φ.a D G) (hh : PullsTo φ.b D' H)
    (hle : H ≤ G) (hE : H E = G E) :
    BPF.OnlyPlace K' B' ⟨φ.W,φ.normalW,φ.b,E⟩ ∧ RelLinEq φ.ρ (K'+B') D' := by
  have hx := h.1.2.1.1
  obtain ⟨L,⟨hL,ha⟩,_⟩ := canonicalLift φ.a hx φ.normalW K h.1.2.1.2.1
  have hl : PushesTo φ.b L K' := by
    intro Q F hF
    let P : Prime X := ⟨_,φ.noExtraction F (by rw [hF,Q.property])⟩
    exact (ha P F rfl).trans (hk F P Q rfl hF).symm
  have ht : TransformsTo φ (K+B) (K'+B') := by
    intro F P Q hP hQ
    rw [Finsupp.add_apply,Finsupp.add_apply,hk F P Q hP hQ,hb F P Q hP hQ]
  obtain ⟨he',J,hJ,hJ'⟩ := Session5.transportRelation hx φ he ht hd
  have hpull : PullsTo φ.a (K+B) (L + (J+G-L)) := by
    rw [show L + (J+G-L) = J+G by abel]
    simpa only [one_smul,sub_add_cancel] using pullbackLinear φ.a _ _ _ _ hJ hg 1
  have hpull' : PullsTo φ.b (K'+B') (L + (J+H-L)) := by
    rw [show L + (J+H-L) = J+H by abel]
    simpa only [one_smul,sub_add_cancel] using pullbackLinear φ.b _ _ _ _ hJ' hh 1
  have heff : 0 ≤ B' := transformsLe φ (show TransformsTo φ 0 0 from
    fun _ _ _ _ _ => rfl) hb h.1.1
  exact ⟨moveOnly φ.a φ.b φ.normalW E h ⟨φ.normal,hK,realCartierOfFactorial hq _⟩
    heff hL ha hl hpull hpull' (sub_le_sub (add_le_add le_rfl hle) le_rfl)
    (by simp only [Finsupp.sub_apply,Finsupp.add_apply,hE]),he'⟩

end BCHM.NV.MovingPlace
end

/-! Lower an effective log canonical boundary on a klt variety so as to
bring one exceptional lc place into the discrepancy interval (0,1). -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}

lemma mixCoeff {K B : Divisor X} {a : Modification W X} {E : Prime W}
    {d b : ℝ} (hd : PullbackCoeff a (K+0) E d) (hb : PullbackCoeff a (K+B) E b) (t : ℝ) :
    PullbackCoeff a (K+(1-t) • B) E (t*d + (1-t)*b) := by
  have h := ((pullsZero a E).add_smul hd t).add_smul hb (1-t)
  rw [show (0:Divisor X) + t • (K+0) + (1-t) • (K+B) = K+(1-t) • B by module,
    Finsupp.zero_apply,zero_add] at h
  exact h

theorem mixKlt (hq : QFactorial X) {K B : Divisor X}
    (h : LC K B) (hk : Klt K 0) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    KltPair K ((1-t) • B) := by
  refine ⟨⟨h.2.1.1,h.2.1.2.1,realCartierOfFactorial hq _⟩,
    smul_nonneg (sub_nonneg.mpr ht') h.1,fun W hw a => ?_⟩
  obtain ⟨L,hL,ha,hl⟩ := hk W hw a
  refine ⟨L,hL,ha,fun E => ?_⟩
  obtain ⟨d,hd,hd'⟩ := hl E
  obtain ⟨b,⟨M,hM,hm,hb⟩,hb'⟩ := h.2.2 W hw a E
  have eq : M = L := (canonicalLift a h.2.1.1 hw K h.2.1.2.1).unique ⟨hM,hm⟩ ⟨hL,ha⟩
  subst M
  refine ⟨_,mixCoeff hd hb t,?_⟩
  linarith only [mul_lt_mul_of_pos_left hd' ht,
    mul_nonneg (sub_nonneg.mpr ht') hb']

theorem lowered (hq : QFactorial X) {K B : Divisor X} (v : Place X) (hv : Exceptional v.a v.E)
    (h : LC K B) (hd : LogDiscrepancy v.a K B v.E 0) (hk : Klt K 0) :
    ∃ C, KltPair K C ∧ LowPlace K C v := by
  obtain ⟨L,hL,ha,hl⟩ := hk _ v.normal v.a
  obtain ⟨d,hd',hdlt⟩ := hl v.E
  obtain ⟨M,hM,hm,hb⟩ := hd
  have eq : M = L := (canonicalLift v.a h.2.1.1 v.normal K h.2.1.2.1).unique
    ⟨hM,hm⟩ ⟨hL,ha⟩
  subst M
  have hp := sub_pos.mpr hdlt
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min one_pos (one_div_pos.mpr hp))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht'
  refine ⟨_,mixKlt hq h hk ht h₁.le,hv,t*(1+L v.E-d),
    ⟨L,hL,ha,?_⟩,((lt_div_iff₀ hp).mp h₂).le⟩
  convert mixCoeff hd' hb t using 1
  ring

end BCHM.NV.MovingPlace
end
