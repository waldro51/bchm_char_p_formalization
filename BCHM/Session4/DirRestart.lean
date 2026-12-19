module

public import BCHM.Session4.DirRepresentative
import BCHM.Session4.DirMovable
import BCHM.Session4.DirSupport
import BCHM.Session4.Strict
import BCHM.Session5.Twists
import BCHM.Session5.Relative
import BCHM.Session5.Box
import BCHM.Session4.NonLocus
import BCHM.Dilution
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import BCHM.Session5.DesNef
import BCHM.Session4.DirAmple
import BCHM.Session4.ExKltComparison
import BCHM.Bridge
import Mathlib.Tactic.Abel

/-! Exchange part of a fractional divisor for an ample summand on the
target of a nonpositive birational contraction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1

variable {k : Type u} [Field k] [IsAlgClosed k] {X W U : Variety k}
    {K B A F : Divisor X} {π : X.S ⟶ U.S}

/-- Testing discrepancies against the pullback coefficient using any
fixed canonical lift. -/
theorem lc_bound (h : SubLC K B) {a : Modification W X} (hw : IsNormal W.S)
    {L : Divisor W} (hl : IsCanonical L) (hp : PushesTo a L K)
    {E : Prime W} {d : ℝ} (hd : PullbackCoeff a (K+B) E d) : d ≤ 1+L E := by
  obtain ⟨e,⟨M,hm,hM,he⟩,hpos⟩ := h.2 W hw a E
  have hml := (canonicalLift a h.1.1 hw K h.1.2.1).unique ⟨hm,hM⟩ ⟨hl,hp⟩
  subst M
  exact (hd.unique he h.1.1).le.trans (sub_le_self _ hpos)

/-- A divisor in the fractional part admits a positive lc margin.
Resolve the original support preserving the dlt open so that the
pullback vanishes at all unit components of the crepant boundary. -/
theorem fraction_margin {p : ℕ} [CharP k p] (hp : p.Prime)
    (hf : QFactorial X) (h : Dlt K B) (hA : 0 ≤ A) (ha : A ≤ Fraction B) :
    ∃ t : ℝ, 0 < t ∧ SubLC K (B+t • A) := by
  obtain ⟨W,a,L,G,hLG,hl,hg,_,hb,_,H,hh,hz,hs⟩ :=
    resolve_dlt_pencil hp h A (realCartierOfFactorial hf A) hA ha
  obtain ⟨t,ht,hup⟩ := upperPerturbation G H
  have hsub : SubPair K (B+t • A) :=
    ⟨h.1.2.1.1,h.1.2.1.2.1,realCartierOfFactorial hf _⟩
  have hs' : SubPair L (G+t • H) :=
    ⟨hLG.1,hLG.2.1,Dilution.realCartierOnRegular hLG.1 (fun x => (hs t x).1) _⟩
  have he : PullsTo a (K+(B+t • A)) (L+(G+t • H)) := by
    simpa only [add_assoc] using pullbackLinear a _ _ _ _ hg hh t
  refine ⟨t,ht,subLCDescends a hLG.1 K _ L _ hsub hl he
    ((sncSubLC L _ hs' (hs t)).mpr (fun E => ?_))⟩
  rcases (hb E).eq_or_lt with hu | hu
  · simp [hu,hz E hu]
  exact (hup E hu).le

theorem snc_away_add (x : X.S) (h : SNCAt B x) (hf : x ∉ support F) (s : ℝ) :
    SNCAt (B+s • F) x := by
  obtain ⟨hreg,n,t,hdim,ht,j,hj,hj'⟩ := h
  have hsub (P : Prime X) (hn : (B+s • F) P ≠ 0) (hx : x ∈ P.locus) : B P ≠ 0 := by
    have hz : F P = 0 := by
      by_contra h
      exact hf (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr h,hx⟩)
    simpa [hz] using hn
  let f : {P : Prime X // (B+s • F) P ≠ 0 ∧ x ∈ P.locus} →
      {P : Prime X // B P ≠ 0 ∧ x ∈ P.locus} :=
    fun P => ⟨P.val,hsub P.val P.property.1 P.property.2,P.property.2⟩
  have hin : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun R => R.val) e)
  exact ⟨hreg,n,t,hdim,ht,j ∘ f,hj.comp hin,fun P => hj' (f P)⟩

/-- A strict interior point of an effective lc perturbation of a dlt
pair is dlt. Any zero discrepancy centre misses the new support. -/
theorem dlt_interior (hf : QFactorial X) (h : Dlt K B) (hF : 0 ≤ F)
    {t s : ℝ} (ht : SubLC K (B+t • F)) (hs : 0 ≤ s) (hst : s < t) :
    Dlt K (B+s • F) := by
  obtain ⟨hb,V,hV,hzero⟩ := h
  have hx := hb.2.1
  have hs' : SubPair K (B+s • F) := ⟨hx.1,hx.2.1,realCartierOfFactorial hf _⟩
  have haux (W : Variety k) (hw : IsNormal W.S) (a : Modification W X) (E : Prime W) :
      ∃ d x, LogDiscrepancy a K B E d ∧ PullbackCoeff a F E x ∧
        LogDiscrepancy a K (B+s • F) E (d-s*x) ∧ 0 ≤ x ∧ t*x ≤ d := by
    obtain ⟨d,⟨L,hl,hp,hc⟩,_⟩ := hb.2.2 W hw a E
    obtain ⟨x,hx',_⟩ := pullbackCoeffUnique hx.1 hw a E F (realCartierOfFactorial hf _)
    have h := hc.add_smul hx' t
    rw [add_assoc K] at h
    refine ⟨d,x,⟨L,hl,hp,hc⟩,hx',⟨L,hl,hp,?_⟩,hx'.nonneg hx.1 hF,
      by linarith only [lc_bound ht hw hl hp h]⟩
    rw [show 1+L E-(d-s*x) = 1+L E-d+s*x by ring]
    simpa only [add_assoc K] using hc.add_smul hx' s
  let T : X.S.Opens := ⟨(support F)ᶜ,(supportClosed F).isOpen_compl⟩
  refine ⟨⟨add_nonneg hb.1 (smul_nonneg hs hF),hs',?_⟩,V ⊓ T,
    fun x hx => snc_away_add x (hV x hx.1) hx.2 s,?_⟩
  · intro W hw a E
    obtain ⟨d,x,_,_,hd,hx,h⟩ := haux W hw a E
    exact ⟨_,hd,sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hst.le hx).trans h)⟩
  intro W hw a E hzero'
  obtain ⟨d,x,hd,hx',he,hx0,h⟩ := haux W hw a E
  have heq := discrepancyUnique hs' hw he hzero'
  have hxzero : x = 0 := le_antisymm (le_of_not_gt fun hpos =>
    by linarith only [mul_lt_mul_of_pos_right hst hpos,heq,h]) hx0
  subst x
  simp only [mul_zero,sub_zero] at heq
  refine ⟨hzero W hw a E (heq ▸ hd),?_⟩
  obtain ⟨O,hO,_,ho⟩ := zero_near hx.1 hw ⊤ trivial hx' (fun P _ => hF P)
  intro hh
  obtain ⟨P,hP,hm⟩ := Set.mem_iUnion₂.mp hh
  exact Finsupp.mem_support_iff.mp hP (ho P
    ((specializes_iff_mem_closure.mpr hm).mem_open O.isOpen hO))

/-- A lower bound on the effect of exchanging representatives, together
with a positive margin on the original fractional part, gives a positive
margin on the new effective divisor. -/
private theorem exchange_bound (hf : QFactorial X) (h : Dlt K B)
    {r : ℝ} (hr : 0 < r) (hA : SubLC K (B+r • A))
    (hF : SubLC K (B+F-(2:ℝ) • A)) :
    ∃ t : ℝ, 0 < t ∧ SubLC K (B+t • F) := by
  let t := r/(2+r)
  have ht : 0 < t := by unfold t; positivity
  have ht' : (2+r)*t = r := mul_div_cancel₀ _ (show 2+r ≠ 0 by positivity)
  have hx := h.1.2.1
  refine ⟨t,ht,⟨hx.1,hx.2.1,realCartierOfFactorial hf _⟩,?_⟩
  intro W hw a E
  obtain ⟨d,⟨L,hl,hp,hc⟩,_⟩ := h.1.2.2 W hw a E
  obtain ⟨x,hx',_⟩ := pullbackCoeffUnique hx.1 hw a E F (realCartierOfFactorial hf _)
  obtain ⟨y,hy',_⟩ := pullbackCoeffUnique hx.1 hw a E A (realCartierOfFactorial hf _)
  have ha := hc.add_smul hy' r
  have hb := (hc.add_smul hx' 1).add_smul hy' (-2)
  rw [add_assoc K] at ha
  rw [one_smul,add_assoc K,neg_smul,← sub_eq_add_neg,add_sub_assoc] at hb
  have h₁ := lc_bound hA hw hl hp ha
  have h₂ := lc_bound hF hw hl hp hb
  refine ⟨d-t*x,⟨L,hl,hp,?_⟩,?_⟩
  · rw [show 1+L E-(d-t*x) = 1+L E-d+t*x by ring]
    simpa only [add_assoc K] using hc.add_smul hx' t
  · apply nonneg_of_mul_nonneg_right _ (show 0 < 2+r by positivity)
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hr.le,congrArg (fun z => z*x) ht']

end BCHM.Directed
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1

variable {k : Type u} [Field k] [IsAlgClosed k] {X W U : Variety k}
    {K B A F : Divisor X} {π : X.S ⟶ U.S}

/-- Twist the two sides of a pullback comparison by the same base
twist. This preserves the entire inequality, including every equality. -/
theorem adjust_graph (φ : BirationalContraction π) (hx : IsNormal X.S)
    {K B G : Divisor X} {L D H : Divisor φ.Y} {M N : Divisor φ.W}
    (hm : PullsTo φ.a (K+B) M) (hn : PullsTo φ.b (L+D) N) (hle : N ≤ M)
    (he : RelLinEq π G B) (hG : TransformsTo φ G H) (hB : TransformsTo φ B D) :
    RelLinEq φ.ρ H D ∧ ∃ M' N', PullsTo φ.a (K+G) M' ∧ PullsTo φ.b (L+H) N' ∧ N' ≤ M' := by
  obtain ⟨he',J,hj,hj'⟩ := Session5.transportRelation hx φ he hG hB
  refine ⟨he',M+J,N+J,?_,?_,add_le_add_left hle J⟩
  · have h := pullbackLinear φ.a _ _ _ _ hm hj 1
    rwa [one_smul,one_smul,show K+B+(G-B)=K+G by abel] at h
  · have h := pullbackLinear φ.b _ _ _ _ hn hj' 1
    rwa [one_smul,one_smul,show L+D+(H-D)=L+H by abel] at h

theorem compare_lc (φ : BirationalContraction π) (h : SubLC K B)
    {L G : Divisor φ.Y} (hl : IsCanonical L) (ht : TransformsTo φ K L)
    (hg : RCartier (L+G)) {M N : Divisor φ.W} (hm : PullsTo φ.a (K+B) M)
    (hn : PullsTo φ.b (L+G) N) (hle : N ≤ M) : SubLC L G := by
  have hx := h.1.1
  obtain ⟨Q,⟨hQ,hQa⟩,_⟩ := canonicalLift φ.a hx φ.normalW K h.1.2.1
  have hQb : PushesTo φ.b Q L := by
    intro P E hE
    let R : Prime X := ⟨_,φ.noExtraction E (by rw [hE]; exact P.property)⟩
    exact (hQa R E rfl).trans (ht E R P rfl hE).symm
  have hM := pullRCartier φ.a hx φ.normalW h.1.2.2 hm
  have hN := pullRCartier φ.b φ.normal φ.normalW hg hn
  have hsub (D : Divisor φ.W) (hd : RCartier D) : SubPair Q (D-Q) :=
    ⟨φ.normalW,hQ,by simpa using hd⟩
  have hP : PullsTo φ.a (K+B) (Q+(M-Q)) := by simpa using hm
  apply subLCDescends φ.b φ.normalW L G Q (N-Q) ⟨φ.normal,hl,hg⟩ hQb (by simpa using hn)
  refine ⟨hsub N hN,?_⟩
  intro T hT a E
  obtain ⟨d,hd,hpos⟩ := h.2 T hT (composeModification a φ.a) E
  obtain ⟨P,hc,hp,hcoeff⟩ := (crepantDiscrepancy φ.a a _ rfl hT K B Q _ h.1
    (hsub M hM) hQa hP E d).mpr hd
  obtain ⟨x,hx',_⟩ := pullbackCoeffUnique φ.normalW hT a E (M-N) (realSub hM hN)
  have hnon := hx'.nonneg φ.normalW (sub_nonneg.mpr hle)
  refine ⟨d+x,⟨P,hc,hp,?_⟩,add_nonneg hpos hnon⟩
  rw [add_sub_cancel]
  rw [add_sub_cancel] at hcoeff
  have hh := hcoeff.add_smul hx' (-1)
  rw [neg_one_smul,← sub_eq_add_neg,sub_sub_cancel,neg_one_mul,← sub_eq_add_neg,sub_sub] at hh
  exact hh

/-- Negativity for a nef source and arbitrary strict transform. -/
theorem compare_ample (φ : BirationalContraction π) (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) (hy : QFactorial φ.Y)
    {D : Divisor X} {G : Divisor φ.Y} (ht : TransformsTo φ D G) (ha : Ample π D)
    {L M : Divisor φ.W} (hl : PullsTo φ.a D L) (hm : PullsTo φ.b G M) : L ≤ M := by
  have hd := ampleReal ha
  have hg := realCartierOfFactorial hy G
  have hL := pullRCartier φ.a hx φ.normalW hd hl
  have hM := pullRCartier φ.b φ.normal φ.normalW hg hm
  have hn : Nef π D := by
    apply (nefCurveCriterion _ hπ hx _ hd).mpr
    intro C hv
    have hn : 0 ≤ C.cls D := by
      by_cases h0 : C.cls = 0
      · simp [h0]
      exact ((ampleConeCriterion _ hπ hx _ hd).mp ha C.cls (curve_mem hv) h0).le
    simpa [Curve.cls,hd] using hn
  apply sub_nonneg.mp
  refine negativity φ.b φ.normal φ.normalW (M-L) 0 ?_ ?_ le_rfl
  · rw [neg_sub]
    apply (nefCurveCriterion _ φ.b.projective φ.normalW _ (realSub hL hM)).mpr
    intro C hv
    have hv' := NV.nefAlong φ.a hx φ.normalW φ.b.f φ.b.projective π hπ φ.ρ
      φ.overBase.symm hn hl
    rw [degreeSub φ.normalW C hL hM,degreePullConstant φ.b φ.normal φ.normalW C hv hg hm,sub_zero]
    exact (nefCurveCriterion _ φ.b.projective φ.normalW _ hL).mp hv' C hv
  · intro P E hP
    let Q : Prime X := ⟨_,φ.noExtraction E (by rw [hP,P.property])⟩
    rw [Finsupp.sub_apply,pullPush φ.b φ.normal φ.normalW hg hm P E hP,
      pullPush φ.a hx φ.normalW hd hl Q E rfl,ht E Q P rfl hP,sub_self,Finsupp.zero_apply]

theorem transform_nonneg (φ : BirationalContraction π)
    {A' : Divisor φ.Y} (ht : TransformsTo φ A A') (ha : 0 ≤ A) : 0 ≤ A' := by
  intro Q
  obtain ⟨E,hE,_⟩ := φ.b.primeOver φ.normal Q
  let P : Prime X := ⟨_,φ.noExtraction E (by rw [hE,Q.property])⟩
  rw [ht E P Q rfl hE]
  exact ha P

/-- Exchange the two divisors in a pair of ample classes on the old
model. Negativity applied to the positive perturbation bounds the
graph error of the negative perturbation by twice the old fractional
summand on the target. -/
private theorem exchange_graph (φ : BirationalContraction π)
    (hπ : ProjectiveOver π) (hx : IsNormal X.S) (hy : QFactorial φ.Y)
    {A' F' : Divisor φ.Y} {H : Divisor X} {H' : Divisor φ.Y}
    (ha : 0 ≤ A) (hc : RCartier A) (ht : TransformsTo φ A A')
    (hH : TransformsTo φ H H') (hplus : Ample π (A+H))
    (he : RelLinEq π F (A-H)) (ht' : TransformsTo φ F F')
    {U V : Divisor φ.W} (hu : PullsTo φ.a F U)
    (hv : PullsTo φ.b (F'-(2:ℝ) • A') V) : V ≤ U := by
  have hneg : TransformsTo φ (A-H) (A'-H') :=
    fun E P Q hP hQ => by simp only [Finsupp.sub_apply,ht E P Q hP hQ,hH E P Q hP hQ]
  have hpos : TransformsTo φ (A+H) (A'+H') :=
    fun E P Q hP hQ => by simp only [Finsupp.add_apply,ht E P Q hP hQ,hH E P Q hP hQ]
  obtain ⟨_,J,hJ,hJ'⟩ := Session5.transportRelation hx φ he ht' hneg
  obtain ⟨P,hP,_⟩ := pullbackExists hx φ.normalW φ.a A hc
  have hL : PullsTo φ.a (A+H) (2 • P-(U-J)) := by
    have h := pullsSub φ.a (pullsSmul φ.a hP (2:ℝ)) (pullsSub φ.a hu hJ)
    rw [show (2:ℝ) • A - (F-(F-(A-H))) = A+H by module,two_smul] at h
    simpa only [two_smul] using h
  have hR : PullsTo φ.b (A'+H') (J-V) := by
    have h := pullsSub φ.b hJ' hv
    rwa [show F'-(A'-H')-(F'-(2:ℝ) • A') = A'+H' by module] at h
  have hle := compare_ample φ hπ hx hy hpos hplus hL hR
  intro E
  have hh := hle E
  simp only [Finsupp.sub_apply,two_smul,Finsupp.add_apply] at hh
  linarith only [hh,(hP E).nonneg hx ha]

end BCHM.Directed
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W U : Variety k}
    {K B A F H : Divisor X} {π : X.S ⟶ U.S} {p : ℕ} [CharP k p] (hp : p.Prime)
include hp

/-- Replace a small amount of the old fractional summand by F and a
diluted representative of the complementary ample class. -/
private theorem exchange_fraction (hπ : ProjectiveOver π) (hf : QFactorial X)
    (h : Dlt K B) (ha : 0 ≤ A) (hA : A ≤ Fraction B) (hF : 0 ≤ F)
    (hsub : SubLC K (B+F-(2:ℝ) • A)) (hH : Ample π H)
    (he : RelLinEq π F (A-H)) :
    ∃ D, Dlt K D ∧ RelLinEq π D B ∧
      (∀ P, B P = 1 ↔ D P = 1) ∧ AmpleFraction π D := by
  obtain ⟨r,hr,hup⟩ := fraction_margin hp hf h ha hA
  obtain ⟨t,ht,hup'⟩ := exchange_bound hf h hr hup hsub
  obtain ⟨s,hs,hst⟩ := exists_between (lt_min ht one_pos)
  have hs' := (hst.trans_le (min_le_right ..)).le
  have hd := dlt_interior hf h hF hup' hs.le (hst.trans_le (min_le_left ..))
  let D := B + s • F - s • A
  have hunit (P) (hP : B P = 1) : A P = 0 := by
    refine le_antisymm ((hA P).trans ?_) (ha P)
    simp [Fraction,hP]
  have hD : 0 ≤ D := by
    apply sub_nonneg.mpr
    apply le_trans _ (le_add_of_nonneg_right (smul_nonneg hs.le hF))
    intro P
    have haP : A P ≤ B P := by
      by_cases he : B P = 1
      · simp [hunit P he,he]
      simpa [Fraction,he] using hA P
    exact (mul_le_of_le_one_left (ha P) hs').trans haP
  have hd' := dlt_lower hd (realCartierOfFactorial hf _) hD
    (sub_le_self _ (smul_nonneg hs.le ha))
  have hretain (P) (hP : B P = 1) : D P = 1 := by
    apply le_antisymm (hd'.1.2.bound P)
    simp only [D,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
      hunit P hP,hP,mul_zero,sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg hs.le (hF P))
  have hfloorExact (P : Prime X) : B P = 1 ↔ D P = 1 := by
    refine ⟨hretain P,fun he => ?_⟩
    by_contra hne
    have hB := lt_of_le_of_ne (h.1.2.bound P) hne
    have hF := hup'.bound P
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hF
    have hb : t * F P ≤ 1-B P := by linarith
    have ht' : s < t := hst.trans_le (min_le_left _ _)
    have hlt : t * (s * F P) < t * (1-B P) := by
      calc
        _ = s * (t * F P) := by ring
        _ ≤ s * (1-B P) := mul_le_mul_of_nonneg_left hb hs.le
        _ < t * (1-B P) := mul_lt_mul_of_pos_right ht' (sub_pos.mpr hB)
    have hsF := (mul_lt_mul_iff_right₀ ht).mp hlt
    have hA := mul_nonneg hs.le (ha P)
    simp only [D,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at he
    linarith
  have hamp := Session5.scaleAmple hH hs
  have hx := h.1.2.1.1
  obtain ⟨J,hJ,hl,_,_,hpert⟩ := Dilution.dltPerturbation hp π hπ K D _ hd'
    (semiample_of_ample hx _ hamp) 1 one_pos
  obtain ⟨hd'',_,hfloor⟩ := hpert 1 zero_le_one (by simp)
  rw [one_smul] at hd''
  simp only [one_smul] at hfloor
  have hamp' : Ample π J := by
    have hJc := realCartierOfFactorial hf J
    apply (ampleConeCriterion π hπ hx J hJc).mpr
    intro α hα hne
    rw [cone_eq hJc (ampleReal hamp)
      (fun _ hv => degree_eq hx hJc (ampleReal hamp) (numericalOfLinear _ hπ hx _ _ hl) hv) hα]
    exact (ampleConeCriterion π hπ hx _ (ampleReal hamp)).mp hamp α hα hne
  refine ⟨D+J,hd'',?_,fun P => (hfloorExact P).trans (hfloor P).symm,J,hJ,hamp',?_⟩
  · apply ((he.smul s).add hl).congrDiff
    dsimp [D]
    module
  intro P
  by_cases hu : (D+J) P = 1
  · have hh := (hfloor P).mp hu
    simp [Finsupp.add_apply,hh] at hu
    rw [Fraction,Finsupp.filter_apply]
    simp [hh,hu]
  simp only [Fraction,Finsupp.filter_apply,ite_eq_left hu]
  exact (le_add_of_nonneg_left hD : J ≤ D+J) P

/-- A nonpositive graph from a pair carrying an ample effective divisor
which is fractional on the target restores an ample fractional summand. -/
theorem restore_fraction_iff (φ : BirationalContraction π)
    (hπ : ProjectiveOver π) (hf : QFactorial X) (h : Dlt K B)
    {L G C A' : Divisor φ.Y} (hy : QFactorial φ.Y) (hg : Dlt L G)
    (ht : TransformsTo φ K L) (hc : 0 ≤ C)
    {M N : Divisor φ.W} (hm : PullsTo φ.a (K+B) M) (hn : PullsTo φ.b (L+G+C) N)
    (hle : N ≤ M) (ha : 0 ≤ A) (hA : Ample π A)
    (htA : TransformsTo φ A A') (hA' : A' ≤ Fraction G) :
    ∃ D, Dlt L D ∧ RelLinEq φ.ρ D G ∧
      (∀ P, G P = 1 ↔ D P = 1) ∧ AmpleFraction φ.ρ D := by
  have hx := h.1.2.1.1
  obtain ⟨H',hH'⟩ := ample_exists φ.projective φ.normal
  obtain ⟨T,hT,_,hT'⟩ := pullbackExists φ.normal φ.normalW φ.b H' (ampleReal hH')
  obtain ⟨H,hH,_⟩ := pushforwardUnique φ.a hx φ.normalW T
  obtain ⟨δ,hδ,ho⟩ := ampleOpen _ hπ hx _ _ hA (realCartierOfFactorial hf H)
  obtain ⟨ε,hε,hεδ⟩ := exists_between hδ
  have htH : TransformsTo φ (ε • H) (ε • H') := by
    intro E P Q hP hQ
    rw [Finsupp.smul_apply,Finsupp.smul_apply,← hT' Q E hQ,← hH P E hP]
  have hpos := ho ε (by rwa [abs_of_pos hε])
  have hneg : Ample π (A-ε • H) := by
    simpa only [neg_smul,← sub_eq_add_neg] using ho (-ε) (by rwa [abs_neg,abs_of_pos hε])
  obtain ⟨F,hF,he,_,_,hpert⟩ := Dilution.dltPerturbation hp π hπ K B _ h
    (semiample_of_ample hx _ hneg) 1 one_pos
  obtain ⟨hd,_,_⟩ := hpert 1 zero_le_one (by simp)
  rw [one_smul] at hd
  obtain ⟨F',htF,_⟩ := transformUnique hx φ F
  have htneg : TransformsTo φ (A-ε • H) (A'-ε • H') :=
    fun E P Q hP hQ => by rw [Finsupp.sub_apply,Finsupp.sub_apply,
      htA E P Q hP hQ,htH E P Q hP hQ]
  refine exchange_fraction hp φ.projective hy hg (transform_nonneg φ htA ha) hA'
    (transform_nonneg φ htF hF) ?_ (Session5.scaleAmple hH' hε)
    (Session5.transportRelation hx φ he htF htneg).1
  obtain ⟨U,hU,_⟩ := pullbackExists hx φ.normalW φ.a F (realCartierOfFactorial hf _)
  obtain ⟨V,hV,_⟩ := pullbackExists φ.normal φ.normalW φ.b (F'-(2:ℝ) • A')
    (realCartierOfFactorial hy _)
  obtain ⟨R,hR,_⟩ := pullbackExists φ.normal φ.normalW φ.b C (realCartierOfFactorial hy _)
  have hle' := exchange_graph φ hπ hx hy ha (ampleReal hA) htA htH hpos he htF hU hV
  refine compare_lc φ hd.1.2 hg.1.2.1.2.1 ht (realCartierOfFactorial hy _)
    (M := M+U) (N := N-R+V) ?_ ?_ ?_
  · simpa only [one_smul,add_assoc] using pullbackLinear φ.a _ _ _ _ hm hU 1
  · rw [show L+(G+F'-(2:ℝ) • A') = (L+G+C)-C+(F'-(2:ℝ) • A') by abel]
    simpa only [one_smul] using pullbackLinear φ.b _ _ _ _ (pullsSub φ.b hn hR) hV 1
  · exact add_le_add ((sub_le_self _ (fun P => (hR P).nonneg φ.normal hc)).trans hle) hle'

/-- Restore an ample fractional summand while keeping each original unit coefficient. -/
theorem restore_fraction (φ : BirationalContraction π)
    (hπ : ProjectiveOver π) (hf : QFactorial X) (h : Dlt K B)
    {L G C A' : Divisor φ.Y} (hy : QFactorial φ.Y) (hg : Dlt L G)
    (ht : TransformsTo φ K L) (hc : 0 ≤ C)
    {M N : Divisor φ.W} (hm : PullsTo φ.a (K+B) M) (hn : PullsTo φ.b (L+G+C) N)
    (hle : N ≤ M) (ha : 0 ≤ A) (hA : Ample π A)
    (htA : TransformsTo φ A A') (hA' : A' ≤ Fraction G) :
    ∃ D, Dlt L D ∧ RelLinEq φ.ρ D G ∧
      (∀ P, G P = 1 → D P = 1) ∧ AmpleFraction φ.ρ D := by
  obtain ⟨D,hD,he,hunits,ha⟩ :=
    restore_fraction_iff hp φ hπ hf h hy hg ht hc hm hn hle ha hA htA hA'
  exact ⟨D,hD,he,fun P => (hunits P).mp,ha⟩

/-- Strictly below the restart parameter the upper lc pair makes every
intermediate boundary dlt. Its original floor is unchanged, so the same
ample exchange works at every such parameter. -/
theorem restart_before (s : Stage U) (hc : 0 ≤ s.C) {v u : ℝ} (hu : 0 ≤ u)
    (huv : u < v) (h : Restart s v) :
    ∃ D, Dlt s.K D ∧ RelLinEq s.π D (s.B+u • s.C) ∧
      (∀ P, s.B P = 1 → D P = 1) ∧ AmpleFraction s.π D := by
  obtain ⟨W,T,q,a,b,L,G,A,A',hn,hq,hf,hd,he,hsmall,ht,_,⟨M,N,hm,hn',hle⟩,ha,_,hA,_,htA,hA'⟩ := h
  let φ : BirationalContraction q :=
    ⟨s.X,s.pair.1.2.1.1,s.π,s.proj,T,hn,a,b,he,fun E hE =>
      by_contra fun hh => hsmall E hh hE⟩
  have hs : SubLC s.K (s.B+v • s.C) :=
    compare_lc φ hd.1.2 s.pair.1.2.1.2.1 ht (realCartierOfFactorial s.fac _)
      hm (by rw [← add_assoc]; exact hn') hle
  have hd' := dlt_interior s.fac s.pair hc hs hu huv
  have hfrac : A' ≤ Fraction (s.B+u • s.C) := by
    intro P
    rw [Fraction,Finsupp.filter_apply]
    have hupp := hs.bound P
    have hn := show 0 ≤ s.C P from hc P
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hupp
    by_cases ho : s.B P = 1
    · have hz : s.C P = 0 := le_antisymm
        (le_of_not_gt fun hpos => by linarith only [hupp,ho,mul_pos (hu.trans_lt huv) hpos]) hn
      simpa [Fraction,Finsupp.filter_apply,hz,ho] using hA' P
    have hn' : s.B P + u*s.C P ≠ 1 := by
      intro hh
      rcases hn.eq_or_lt with hz | hpos
      · exact ho (by simpa [← hz] using hh)
      · linarith only [hh,hupp,mul_lt_mul_of_pos_right huv hpos]
    have h' : A' P ≤ s.B P := by simpa [Fraction,Finsupp.filter_apply,ho] using hA' P
    simpa [Fraction,Finsupp.filter_apply,hn'] using h'.trans (le_add_of_nonneg_right (mul_nonneg hu hn))
  have heq : PullsTo b (s.K+(s.B+u • s.C)+(v-u) • s.C) N := by
    rw [show s.K+(s.B+u • s.C)+(v-u) • s.C = s.D+v • s.C by unfold Stage.D; module]
    exact hn'
  obtain ⟨D,hD,hlin,hretain,hamp⟩ :=
    restore_fraction hp φ hq hf hd s.fac hd' ht (smul_nonneg (sub_nonneg.mpr huv.le) hc)
      hm heq hle ha hA htA hfrac
  refine ⟨D,hD,hlin,fun P hP => hretain P (le_antisymm (hd'.1.2.bound P) ?_),hamp⟩
  exact hP.symm.le.trans ((le_add_of_nonneg_right (smul_nonneg hu hc) :
    s.B ≤ s.B+u • s.C) P)

end BCHM.Directed
end

/-! The upper endpoint of a restart need not itself be dlt. Lowering
the whole floor on the original model and applying the nonpositive
comparison produces an equivalent klt adjoint with big boundary. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {K B : Divisor X} {π : X.S ⟶ U.S} {p : ℕ} [CharP k p] (hp : p.Prime)
include hp

private theorem lower_all (hπ : ProjectiveOver π) (hf : QFactorial X)
    (h : Dlt K B) (ham : AmpleFraction π B) :
    ∃ G, KltPair K G ∧ Big π G ∧ RelLinEq π G B := by
  obtain ⟨A,ha,hA,hfrac⟩ := ham
  have hAB : A ≤ B := by
    intro P
    refine (hfrac P).trans ?_
    by_cases he : B P = 1 <;> simp [Fraction,he]
  have hhalf : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨δ,hδ,hopen⟩ := ampleOpen _ hπ h.1.2.1.1 _ B
    (Session5.scaleAmple hA hhalf) (realCartierOfFactorial hf B)
  obtain ⟨t,ht,hlt⟩ := exists_between (lt_min hδ hhalf)
  let H := (1/2 : ℝ) • A + t • B
  have hamp : Ample π H := hopen t (by rw [abs_of_pos ht]; exact hlt.trans_le (min_le_left ..))
  let D := B-H
  have hD : 0 ≤ D := by
    apply sub_nonneg.mpr
    intro Q
    simp only [H,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    linarith only [hAB Q,mul_le_mul_of_nonneg_right (hlt.trans_le (min_le_right ..)).le
      (show 0 ≤ B Q from h.1.1 Q)]
  have hle : D ≤ B := sub_le_self _ (add_nonneg (smul_nonneg hhalf.le ha)
    (smul_nonneg ht.le h.1.1))
  have hd := dlt_lower h (realCartierOfFactorial hf _) hD hle
  have he (Q) : D Q ≠ 1 := by
    intro hh
    have hQ := le_antisymm (h.1.2.bound Q) (hh.symm.le.trans (hle Q))
    simp only [D,H,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hQ] at hh
    linarith only [ht,hh,show 0 ≤ A Q from ha Q]
  obtain ⟨G,hG,hbig,hrel⟩ := add_ample_klt hp hπ hd he H hamp
  exact ⟨G,hG,hbig,hrel.symm.congrDiff (by dsimp [D]; abel)⟩

theorem restart_limit (s : Stage U) (hc : 0 ≤ s.C) {u v : ℝ} (hu : 0 ≤ u)
    (hle : u ≤ v) (h : Restart s v) :
    ∃ G, KltPair s.K G ∧ Big s.π G ∧ RelLinEq s.π (s.K+G) (s.D+u • s.C) := by
  rcases hle.eq_or_lt with heq|hlt
  · subst u
    obtain ⟨W,T,q,a,b,L,G,A,A',hn,hq,hf,hd,he,hsmall,ht,hB,
      ⟨M,N,hm,hn',hle⟩,ha,_,hA,hfrac,_⟩ := h
    let φ : BirationalContraction q :=
      ⟨s.X,s.pair.1.2.1.1,s.π,s.proj,T,hn,a,b,he,fun E hE =>
        by_contra fun hh => hsmall E hh hE⟩
    obtain ⟨F,hF,hbig,hlin⟩ := lower_all hp hq hf hd ⟨A,ha,hA,hfrac⟩
    obtain ⟨H,hH,_⟩ := transformUnique hF.1.1 φ F
    change PullsTo b (s.K+s.B+v • s.C) N at hn'
    rw [add_assoc] at hn'
    obtain ⟨he',M',N',hm',hn'',hle'⟩ := adjust_graph φ hF.1.1 hm hn' hle hlin hH hB
    have hK := s.pair.1.2.1.2.1
    have hcart := realCartierOfFactorial s.fac (s.K+H)
    refine ⟨H,⟨⟨φ.normal,hK,hcart⟩,transform_nonneg φ hH hF.2.1,
      kltFromComparison φ _ _ hF _ _ hK ht hcart _ _ hm' hn'' hle'⟩,
      bigTransform hq hF.1.1 φ _ _ hbig hH,?_⟩
    exact he'.congrDiff (by unfold Stage.D; abel)
  obtain ⟨D,hd,he,_,ha⟩ := restart_before hp s hc hu hlt h
  obtain ⟨G,hG,hbig,hrel⟩ := lower_all hp s.proj s.fac hd ha
  exact ⟨G,hG,hbig,(hrel.trans he).congrDiff (by unfold Stage.D; abel)⟩

end BCHM.Directed
end
