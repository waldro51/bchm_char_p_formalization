module

import BCHM.Session1.SystemsScalingStep
public import BCHM.Session1.SystemsProgram
public import BCHM.Session1.SystemsPush
public import BCHM.Session1.SystemsMori
import BCHM.Session1.SystemsTwists
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.SystemsMix
import BCHM.Session1.SystemsOrders
import BCHM.Session1.SystemsDouble
import BCHM.Session1.SystemsBranch
import BCHM.Session1.SystemsMeeting
import BCHM.Session1.Linear
import BCHM.Session5.Ample
import BCHM.Session5.Box
import BCHM.Session4.DirRepresentative
import BCHM.Session4.DirIso
import BCHM.Session4.Margin
import BCHM.Session1.SystemsSaturation
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import BCHM.Bridge
import BCHM.Numerical
import BCHM.Divisors
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A scaling program for the negative of a vertical prime. Choose a big
klt representative with the same relative numerical class up to scale.
Negativity retains this prime and its entire image at each wall. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Vertical
open Marked Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {U X : Variety k}
    {π : X.S ⟶ U.S} {K B D H : Divisor X} {S : Prime X}
    {s t : Stage U} {v c : ℝ} {p : ℕ} [CharP k p]

theorem primeNN (P : Prime X) : 0 ≤ P.divisor := by
  intro Q
  simp [Prime.divisor,Finsupp.single_apply]
  split <;> simp

theorem retains (w : Wall s t v) {R : Prime s.X} (hc : 0 < c)
    (h : NumEq s.π s.D (-(c • R.divisor))) :
    ∃ Q : Prime t.X, TransformsTo (wallMap w) R.divisor Q.divisor ∧ t.π Q.val = s.π R.val := by
  have hx := s.pair.1.2.1.1
  have hr := realCartierOfFactorial s.fac
  have hnum : NumEq w.f.f (-s.D) (c • R.divisor) := by
    refine ⟨hr _,fun C hv => ?_⟩
    have h₀ := h.2 C (fun x y => by rw [← w.left]; exact congrArg w.q (hv x y))
    rw [show -s.D-c • R.divisor = -(s.D-(-(c • R.divisor))) by abel]
    simpa only [neg_one_smul] using (degree_smul hx C h.1 (-1)).trans (by rw [h₀,mul_zero])
  have ha := scale (lowerAmple hx w.f.projective w.neg (hr _) hnum) (inv_pos.mpr hc)
  rw [inv_smul_smul₀ hc.ne'] at ha
  have hf : Order.coheight (w.f.f R.val) = 1 := by
    by_contra hn
    have hh := negativity w.f w.cf.2.1 hx (-R.divisor) 0
      (by rw [neg_neg];exact Session5.nefOfAmple ha) (by
        intro P E he
        have hne : R ≠ E := by rintro rfl;exact hn (by rw [he,P.property])
        simp [Prime.divisor,hne]) le_rfl
    exact (not_le_of_gt (zero_lt_one : (0:ℝ) < 1)) (by simpa [Prime.divisor] using hh R)
  obtain ⟨E,he⟩ := (w.a.primeOver hx R).exists
  have hg : Order.coheight (w.b.f E.val) = 1 := by
    apply Resolution.coheight_one w.g w.cg.2.1
    rw [← Scheme.Hom.comp_apply,← w.comm,Scheme.Hom.comp_apply,he,hf]
  let Q : Prime t.X := ⟨w.b.f E.val,hg⟩
  refine ⟨Q,?_,?_⟩
  · intro F A B ha hb
    have heq : R = A ↔ Q = B := by
      constructor
      · rintro rfl
        have hh : E = F := (w.a.primeOver hx R).unique he ha
        exact Subtype.ext ((congrArg w.b.f (congrArg Subtype.val hh)).trans hb)
      rintro rfl
      have hh : E = F := (w.b.primeOver t.pair.1.2.1.1 Q).unique rfl hb
      exact Subtype.ext (he.symm.trans ((congrArg w.a.f (congrArg Subtype.val hh)).trans ha))
    simp [Prime.divisor,Finsupp.single_apply,heq]
  change t.π (w.b.f E.val) = _
  rw [← he,← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply]
  exact congrArg (fun f : w.W.S ⟶ U.S => f E.val) (wallMap w).overBase.symm

theorem carry (w : Wall s t v) {R : Prime s.X} {Q : Prime t.X}
    (h : NumEq s.π s.D (-(c • R.divisor)))
    (htr : TransformsTo (wallMap w) R.divisor Q.divisor) :
    NumEq t.π t.D (-(c • Q.divisor)) := by
  obtain ⟨L,_,ha,hb⟩ := w.canonical
  refine numerical_transform s.π s.pair.1.2.1.1 (φ := wallMap w) t.fac ?_ ?_ h
  · intro E P Z hp hz
    rw [Stage.D,Stage.D,Finsupp.add_apply,Finsupp.add_apply,w.boundary E P Z hp hz,
      ← ha P E hp,← hb Z E hz]
  intro E P Z hp hz
  simp only [Finsupp.neg_apply,Finsupp.smul_apply,htr E P Z hp hz]

theorem fanoOfBig (hp : p.Prime) (hr : InRange p X) (hf : Contraction π)
    (hq : QFactorial X) (hk : KltPair K B) (hb : Big π B) (ht : NumEq π (K+B) 0) :
    FanoType π := by
  obtain ⟨A,ha,hle⟩ := hb
  have hrc := realCartierOfFactorial hq
  obtain ⟨ε,hε,hk'⟩ := kltSmallAddition hp K B (B-A) hk (hrc _) (sub_nonneg.mpr hle)
  let t := min ε 1
  have ht' : 0 < t := lt_min hε one_pos
  let C := B-t • A
  have hC : KltPair K C := by
    apply Session5.kltDown hq (hk' t ht'.le (min_le_left _ _))
    · apply sub_nonneg.mpr
      exact (smul_le_smul_of_nonneg_left hle ht'.le).trans
        (smul_le_of_le_one_left hk.2.1 (min_le_right _ _))
    rw [smul_sub,← add_sub_assoc]
    exact sub_le_sub (le_add_of_nonneg_right (smul_nonneg ht'.le hk.2.1)) le_rfl
  have hneg : Ample π (-(K+C)) := by
    apply lowerAmple hk.1.1 hf.1 (scale ha ht') (hrc _)
    change RCartier _ ∧ _
    rw [show t • A - -(K+C) = K+B by unfold C; abel]
    simpa only [NumEq,sub_zero] using ht
  have hm : BPF.Margin π K C 0 := by
    refine ⟨hC,⟨1,one_pos,?_⟩,⟨hrc _,fun F hF s hs => ?_⟩,1,one_pos,?_⟩
    · simpa using (twistZero π).1
    · simpa using scale hF hs
    simpa only [smul_zero,zero_sub] using
      (show Nef π (-(K+C)) ∧ Big π (-(K+C)) from ⟨Session5.nefOfAmple hneg,_,hneg,le_rfl⟩)
  obtain ⟨D,m,_,hD,hDk,hA⟩ := Session4.makeMargin hp hf.1 hq hm
  exact ⟨K,D,hDk,hD,by simpa using hA⟩

theorem align (hf : Contraction π) (hq : QFactorial X) (hc : IsCanonical K)
    (h : FanoType π) : ∃ B, KltPair K B ∧ RationalDiv B ∧ Ample π (-(K+B)) := by
  obtain ⟨L,B,hk,hr,ha⟩ := h
  have hx := hk.1.1
  obtain ⟨t,ht⟩ := canonicalFrames hx K L hc hk.1.2.1
  refine ⟨B,⟨⟨hx,hc,realCartierOfFactorial hq _⟩,hk.2.1,?_⟩,hr,?_⟩
  · intro W hw a
    obtain ⟨M,hM,hp,hlt⟩ := hk.2.2 W hw a
    obtain ⟨F,hF,_⟩ := principalExists (a.pull t) ((map_ne_zero_iff _ a.pull.injective).mpr ht.1)
    refine ⟨M+F,hM.changeFrame hF,?_,fun E => ?_⟩
    · intro P E he
      rw [Finsupp.add_apply,hp P E he,hF.2,a.ord_pull hx hw E P he,← ht.2 P,
        Finsupp.sub_apply,add_sub_cancel]
    obtain ⟨d,hd,hpos⟩ := hlt E
    have he := coeffAdd hd (coeffPrincipal ht)
    rw [show L+B+(K-L) = K+B by abel] at he
    refine ⟨_,he,?_⟩
    rw [Finsupp.add_apply,hF.2]
    linarith
  apply lowerAmple hx hf.1 ha (realCartierOfFactorial hq _)
  apply numericalOfLinear π hf.1 hx
  have htw : BaseTwist π (K-L) := Meeting.twistOfLocal hf hx
    fun x => ⟨⊤,t,trivial,ht.1,fun P _ => ht.2 P⟩
  exact ⟨1,fun _ => 1,fun _ => K-L,fun _ => htw,by
    rw [Finset.univ_unique,Finset.sum_singleton,one_smul]; abel⟩

private theorem pseudo (hf : Contraction π) (hx : IsNormal X.S) (hq : QFactorial X)
    (hc : 0 < c) (ht : BaseTwist π H) (hle : S.divisor ≤ H)
    (h : NumEq π D (-(c • S.divisor))) : PseudoEffective π D := by
  refine ⟨realCartierOfFactorial hq _,fun A ha t hpos => ?_⟩
  let F := c • H - c • S.divisor
  have h₁ : NumEq π (F+t • A) (-(c • S.divisor)+t • A) := by
    apply numericalOfLinear π hf.1 hx
    exact ⟨1,fun _ => c,fun _ => H,fun _ => ht,by
      rw [Finset.univ_unique,Finset.sum_singleton]; unfold F; abel⟩
  have h₂ : NumEq π (-(c • S.divisor)+t • A) (D+t • A) := by
    refine ⟨realCartierOfFactorial hq _,fun C hv => ?_⟩
    rw [show -(c • S.divisor)+t • A-(D+t • A) = -(D-(-(c • S.divisor))) by abel]
    simpa only [neg_one_smul] using (degree_smul hx C h.1 (-1)).trans (by rw [h.2 C hv,mul_zero])
  apply bigOfNumerical π hf.1 hx _ _ h₂
  exact bigOfNumerical π hf.1 hx _ _ h₁ ⟨_,scale ha hpos,le_add_of_nonneg_left
    (sub_nonneg.mpr (smul_le_smul_of_nonneg_left hle hc.le))⟩

theorem starting (hp : p.Prime) (hf : Contraction π) (hq : QFactorial X)
    (hk : KltPair K B) (ha : Ample π (-(K+B)))
    (ht : BaseTwist π H) (hle : S.divisor ≤ H) :
    ∃ (G : Divisor X) (c : ℝ), 0 < c ∧ KltPair K G ∧ Big π G ∧
      NumEq π (K+G) (-(c • S.divisor)) ∧ PseudoEffective π (K+G) := by
  have hx := hk.1.1
  obtain ⟨ε,hε,hA⟩ := ampleOpen π hf.1 hx _ S.divisor ha (realCartierOfFactorial hq _)
  let c := ε/2
  have hc : 0 < c := half_pos hε
  have ha' := hA (-c) (by rw [abs_neg,abs_of_pos hc];exact half_lt_self hε)
  obtain ⟨G,hG,hbig,he⟩ := Directed.add_ample_klt hp hf.1 (MarkedScaling.dltOfKlt hk)
    (fun P => (kltCoeff hk P).ne) _ ha'
  rw [← add_assoc,add_neg_cancel,zero_add,neg_smul] at he
  have hnum : NumEq π (K+G) (-(c • S.divisor)) := by
    apply numericalOfLinear π hf.1 hx
    obtain ⟨n,u,L,hL,he⟩ := he
    refine ⟨n,fun i => -u i,L,hL,?_⟩
    simp only [neg_smul,Finset.sum_neg_distrib,← he,neg_sub]
  exact ⟨G,c,hc,hG,hbig,hnum,pseudo hf hx hq hc ht hle hnum⟩

/-- The relative equation of a base divisor is enough to test
pseudo-effectivity and to recover a rational twist at the end. -/
def Supported {Y : Variety k} (f : Y.S ⟶ U.S) (R : Prime Y) (H : Divisor Y) : Prop :=
  R.divisor ≤ H ∧ H ∈ rationalTwists f ∧
    ∀ P : Prime Y, H P ≠ 0 → f R.val ⤳ f P.val

theorem Supported.next (w : Wall s t v) {R : Prime s.X} {Q : Prime t.X}
    {H : Divisor s.X} (hf : Contraction s.π) (h : Supported s.π R H)
    (htr : TransformsTo (wallMap w) R.divisor Q.divisor)
    (he : t.π Q.val = s.π R.val) : ∃ H', Supported t.π Q H' := by
  have hx := s.pair.1.2.1.1
  obtain ⟨H',hh,_⟩ := transformUnique hx (wallMap w) H
  refine ⟨H',fun P => ?_,(transportedTwist (wallMap w) hx hf hh h.2.1).1,fun P hP => ?_⟩
  · obtain ⟨E,T,ha,hb⟩ := lifted (wallMap w) P
    rw [htr E T P ha hb,hh E T P ha hb]
    exact h.1 T
  obtain ⟨E,T,ha,hb⟩ := lifted (wallMap w) P
  rw [hh E T P ha hb] at hP
  rw [he,← hb]
  have hspec := h.2.2 T hP
  rw [← ha] at hspec
  exact ((congrArg (fun g : w.W.S ⟶ U.S => g E.val) (wallMap w).overBase) ▸
    (show s.π R.val ⤳ ((wallMap w).a.f ≫ s.π) E.val from hspec) :
    s.π R.val ⤳ ((wallMap w).b.f ≫ (wallMap w).ρ) E.val)

theorem Supported.single (hx : IsNormal X.S) (hf : Contraction π) (hq : QFactorial X)
    (h : Supported π S H) (hn : Nef π (-S.divisor)) :
    π ⁻¹' closure ({π S.val} : Set U.S) = S.locus ∧ QRel π S.divisor 0 := by
  have : LocallyOfFiniteType X.toSpec := X.locallyFiniteType
  have : JacobsonSpace X.S := LocallyOfFiniteType.jacobsonSpace X.toSpec
  have hp := isProper_of_isProjectiveMorphism _ hf.1.1
  have hsup : support S.divisor = S.locus := by simp [support,Prime.divisor]
  have hsat := verticalSaturation hx hf S hq hn
  rw [hsup] at hsat
  have he : π ⁻¹' closure ({π S.val} : Set U.S) = S.locus := by
    refine Set.Subset.antisymm ((Set.preimage_mono (closure_minimal ?_
      (π.isClosedMap S.locus isClosed_closure))).trans hsat) ?_
    · exact Set.singleton_subset_iff.mpr ⟨S.val,subset_closure (Set.mem_singleton _),rfl⟩
    exact fun x hx => ((specializes_iff_mem_closure.mpr hx).map π.continuous).mem_closure
  refine ⟨he,?_⟩
  have hqH : QCartier H := by
    obtain ⟨m,hm,h'⟩ := h.2.1
    exact ⟨m,hm,h'.1⟩
  obtain ⟨a,ha⟩ := rationalOfQCartier hqH S
  have hp : 0 < (a:ℝ) := by
    rw [← ha]
    exact lt_of_lt_of_le (by simp [Prime.divisor] : 0 < S.divisor S) (h.1 S)
  have heH : H = (a:ℝ) • S.divisor := by
    ext P
    by_cases he' : S = P
    · subst P
      simp [Prime.divisor,ha]
    have hz : H P = 0 := by
      by_contra hne
      exact he' (Meeting.primeEq (P := P) (Q := S) (by
        rw [← he];exact (h.2.2 P hne).mem_closure)).symm
    simp [hz,Prime.divisor,he']
  have htw := rationalScale (s := a⁻¹) h.2.1
  rw [heH,Rat.cast_inv,inv_smul_smul₀ hp.ne'] at htw
  change S.divisor - 0 ∈ rationalTwists π
  rwa [sub_zero]

private theorem endNef (hx : IsNormal X.S) (hf : Contraction π) (hq : QFactorial X)
    (hc : 0 < c) (h : NumEq π D (-(c • S.divisor))) (hn : Nef π D) :
    Nef π (-S.divisor) := by
  have hrc := realCartierOfFactorial hq
  apply (nefCurveCriterion π hf.1 hx _ (hrc _)).mpr
  intro C hv
  apply nonneg_of_mul_nonneg_right _ hc
  rw [← degree_smul hx C (hrc _),smul_neg,← degree_eq hx (hrc _) (hrc _) h hv]
  exact (nefCurveCriterion π hf.1 hx D hn.1).mp hn C hv

private theorem endTrivial (hx : IsNormal X.S) (hf : Contraction π) (hq : QFactorial X)
    (h : NumEq π D (-(c • S.divisor))) (ht : QRel π S.divisor 0) :
    NumEq π D 0 := by
  have hrc := realCartierOfFactorial hq
  obtain ⟨m,hm,ht⟩ := ht
  have hs : NumEq π S.divisor 0 := by
    apply numericalOfLinear π hf.1 hx
    refine ⟨1,fun _ => (m:ℝ)⁻¹,fun _ => m • (S.divisor-0),fun _ => ht,?_⟩
    rw [Finset.univ_unique,Finset.sum_singleton,← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ (by positivity : (m:ℝ) ≠ 0)]
  refine ⟨hrc _,fun C hv => ?_⟩
  have hd := hs.2 C hv
  rw [sub_zero] at hd ⊢
  rw [degree_eq hx (hrc _) (hrc _) h hv,← neg_smul,degree_smul hx C (hrc _),hd,mul_zero]

set_option maxHeartbeats 1500000 in
theorem verticalProgram (hp : p.Prime) (hr : InRange p X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim X.S ≤ n₀) (hf : Contraction π)
    (hq : QFactorial X) (hc : IsCanonical K) (hft : FanoType π) (hH : BaseTwist π H)
    (hle : S.divisor ≤ H) (hsup : ∀ P : Prime X, H P ≠ 0 → π S.val ⤳ π P.val)
    (P : ∀ Y : Variety k, (Y.S ⟶ U.S) → Divisor Y → Prime Y → Prop)
    (hi : P X π K S)
    (step : ∀ {s t : Stage U} {u : ℝ} (w : Wall s t u) {R : Prime s.X} {Q : Prime t.X}
      {c : ℝ}, 0 < c → NumEq s.π s.D (-(c • R.divisor)) → Contraction s.π →
      TransformsTo (wallMap w) R.divisor Q.divisor → t.π Q.val = s.π R.val →
      P s.X s.π s.K R → P t.X t.π t.K Q) :
    ∃ (Y : Variety k) (g : Y.S ⟶ U.S) (J : Divisor Y) (R : Prime Y),
      Contraction g ∧ QFactorial Y ∧ FanoType g ∧
      g ⁻¹' closure ({π S.val} : Set U.S) = R.locus ∧
      QRel g R.divisor 0 ∧ P Y g J R := by
  obtain ⟨B,hk,_,ha⟩ := align hf hq hc hft
  obtain ⟨G,c,hc',hG,hbig,hnum,hps⟩ := starting hp hf hq hk ha hH hle
  let r : Stage U := ⟨X,π,hf.1,hq,K,G,-(K+B),MarkedScaling.dltOfKlt hG⟩
  obtain ⟨b,hb,hup⟩ := Marked.upper hG.1.1 hf.1 ha hG.1.2.2
  obtain ⟨s,v,m,hzero,_,hseg,hend,_⟩ :=
    MarkedScaling.endpoint hp r hr pr hd₀ hG ha b hb hup (Or.inr (Or.inl hbig))
  have h (i : ℕ) (hi' : i ≤ m) :
      Contraction (s i).π ∧ InRange p (s i).X ∧ Big (s i).π (s i).B ∧
      ∃ R H', Supported (s i).π R H' ∧ (s i).π R.val = π S.val ∧
        NumEq (s i).π (s i).D (-(c • R.divisor)) ∧ P (s i).X (s i).π (s i).K R := by
    induction i with
    | zero =>
      rw [hzero]
      exact ⟨hf,hr,hbig,S,H,⟨hle,⟨1,one_pos,by rwa [one_smul]⟩,hsup⟩,rfl,hnum,hi⟩
    | succ i ih =>
      obtain ⟨hf',hr',hb',R,T,hT,he,hn,hP⟩ := ih (by omega)
      obtain ⟨w⟩ := (hseg.2 i hi').2
      obtain ⟨Q,hQ,hfQ⟩ := retains w hc' hn
      obtain ⟨H',hH'⟩ := Supported.next w hf' hT hQ hfQ
      have hx := (s i).pair.1.2.1.1
      have hd := (Meeting.modificationDim w.b).symm.trans (Meeting.modificationDim w.a)
      exact ⟨transportedContraction (wallMap w) hx hf',⟨hr'.1,hd.trans_lt hr'.2⟩,
        bigTransform (s i).proj hx (wallMap w) _ _ hb' w.boundary,Q,H',hH',hfQ.trans he,
        carry w hn hQ,step w hc' hn hf' hQ hfQ hP⟩
  obtain ⟨hg,hr',hb',R,T,hT,he,hn,hP⟩ := h m le_rfl
  have hk' := (hseg.1 m le_rfl).1
  have hx := hk'.1.1
  have hnf := endNef hx hg (s m).fac hc' hn (hend hps)
  obtain ⟨hR,ht⟩ := Supported.single hx hg (s m).fac hT hnf
  rw [he] at hR
  exact ⟨_,_,_,_,hg,(s m).fac,fanoOfBig hp hr' hg (s m).fac hk' hb'
    (endTrivial hx hg (s m).fac hn ht),hR,ht,hP⟩

end BCHM.Bounded.Vertical
end
