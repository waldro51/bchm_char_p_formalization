module

public import BCHM.Session1.SystemsProgram
public import BCHM.Session1.SystemsVerticalGraph
public import BCHM.Session1.SystemsExtract
import BCHM.Session1.SystemsPlace
import BCHM.Session1.SystemsBranch
import BCHM.Session1.SystemsPush
import BCHM.Session1.SystemsMori
import BCHM.Session1.SystemsOpenRows
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.SystemsTwists
import BCHM.Session1.Linear
import BCHM.Session1.Small
import BCHM.Session2.ResolutionOpen
import BCHM.Session3.OpenModel
import BCHM.Session4.ExDimension
import BCHM.Session5.MovContractions
import BCHM.Session5.Ample
import BCHM.Cone
import BCHM.Session4.Margin
import BCHM.Divisors
import BCHM.Numerical
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An lc place becomes a prime on a model of Fano type after mixing
the boundary with a log Fano witness. The crepant klt pullback has
nef and big negative adjoint, so the ample margin lemma applies at zero. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Vertical
open Marked Computing Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {U X Y W : Variety k}
    {π : X.S ⟶ U.S} {K B C H : Divisor X} {p : ℕ} [CharP k p]
    {a : Modification W X} {E : Prime W} {D : Prime U} {O : U.S.Opens}

private theorem mixFano (hf : Contraction π) (hq : QFactorial X) (hk : KltPair K B)
    (ha : Ample π (-(K+B))) (h : Completion π K C)
    (hw : IsNormal W.S) (he : LogDiscrepancy a K C E 0) :
    ∃ A : Divisor X, KltPair K A ∧ Ample π (-(K+A)) ∧
      ∃ d, LogDiscrepancy a K A E d ∧ d ≤ 1 := by
  obtain ⟨e,he',hd⟩ := discPositive hk hw a E
  let s := min 1 (1/e)
  have hs : 0 < s := lt_min one_pos (one_div_pos.mpr he')
  have hs' : 0 ≤ 1-s := sub_nonneg.mpr (min_le_left _ _)
  have hle : s*e ≤ 1 := (le_div_iff₀ he').mp (min_le_right _ _)
  let A := s • B + (1-s) • C
  have hl := h.2.1
  refine ⟨A,⟨⟨hk.1.1,hk.1.2.1,realCartierOfFactorial hq _⟩,
    add_nonneg (smul_nonneg hs.le hk.2.1) (smul_nonneg hs' hl.1),?_⟩,?_,_,
    discrepancyMix hk hl hw a E hd he s,by simpa using hle⟩
  · intro T ht b
    obtain ⟨L,⟨hL,hp⟩,_⟩ := canonicalLift b hk.1.1 ht K hk.1.2.1
    refine ⟨L,hL,hp,fun F => ?_⟩
    obtain ⟨d,hd,h⟩ := discPositive hk ht b F
    obtain ⟨g,hg,hg'⟩ := hl.2.2 T ht b F
    obtain ⟨M,hM,hq,hf⟩ := discrepancyMix hk hl ht b F h hg s
    obtain rfl := (canonicalLift b hk.1.1 ht K hk.1.2.1).unique ⟨hL,hp⟩ ⟨hM,hq⟩
    exact ⟨_,hf,sub_lt_self _ (add_pos_of_pos_of_nonneg (mul_pos hs hd) (mul_nonneg hs' hg'))⟩
  apply lowerAmple hk.1.1 hf.1 (scale ha hs) (realCartierOfFactorial hq _)
  apply numericalOfLinear π hf.1 hk.1.1
  obtain ⟨m,hm,ht⟩ := h.2.2
  refine ⟨1,fun _ => (1-s)*(m:ℝ)⁻¹,fun _ => m • (K+C-0),fun _ => ht,?_⟩
  rw [Finset.univ_unique,Finset.sum_singleton,mul_smul,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by positivity : (m:ℝ) ≠ 0),sub_zero]
  unfold A
  simp only [smul_neg,smul_add,sub_smul,one_smul]
  abel

private theorem nefLift (hf : Contraction π) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {b : Modification Y X} {L : Divisor Y} (ha : Ample π B) (hb : PullsTo b B L)
    (hl : RCartier L) : Nef (b.f ≫ π) L := by
  have hg := NV.contractionComp (NV.contractionOfModification b hx) hf
  obtain ⟨G,hG,hres,_⟩ := pull_representative b hx (ampleReal ha)
  have he : G = L := Finsupp.ext (fun P => (hG P).unique (hb P) hx)
  rw [he] at hres
  apply (nefCurveCriterion _ hg.1 hy _ hl).mpr
  intro C hv
  obtain ⟨α,hα,hpush⟩ := push_curve_class hx hy b.projective C hv
  have hd := hpush B L hres
  rw [Curve.cls,if_pos hl] at hd
  rw [hd]
  exact cone_nonneg (ampleReal ha)
    ((nefCurveCriterion _ hf.1 hx _ (ampleReal ha)).mp (Session5.nefOfAmple ha)) hα

private theorem fanoLift (hp : p.Prime) (hr : InRange p X) (hf : Contraction π)
    (hx : IsNormal X.S) (hq : QFactorial Y) {b : Modification Y X}
    {L G : Divisor Y} (hk : KltPair L G) (ha : Ample π (-(K+B)))
    (hb : PullsTo b (K+B) (L+G)) : FanoType (b.f ≫ π) := by
  have hy := hk.1.1
  have hg := NV.contractionComp (NV.contractionOfModification b hx) hf
  have hi : PullsTo b (-(K+B)) (-(L+G)) := by
    intro P
    simpa only [neg_one_smul,neg_one_mul,Finsupp.neg_apply] using coeffSmul (hb P) (-1)
  have hn := nefLift hf hx hy ha hi (realCartierOfFactorial hq _)
  have hbig := (birationalPositivity π hf.1 hx b hy _ _ (ampleReal ha) hi).1.mp
    ⟨_,ha,le_rfl⟩
  have hm : BPF.Margin (b.f ≫ π) L G 0 := by
    refine ⟨hk,⟨1,one_pos,?_⟩,⟨realZero,fun F hF s hs => ?_⟩,1,one_pos,?_⟩
    · simpa using (twistZero (b.f ≫ π)).1
    · simpa using scale hF hs
    simpa only [smul_zero,zero_sub] using And.intro hn hbig
  obtain ⟨A,m,_,hA,hAk,hamp⟩ := Session4.makeMargin hp hg.1 hq hm
  exact ⟨L,A,hAk,hA,by simpa using hamp⟩

private theorem upCompletion (hf : Contraction π) (hc : Completion π K C)
    (hw : IsNormal W.S) (hd : LogDiscrepancy a K C E 0)
    {b : Modification Y X} {L : Divisor Y} {Q : Prime Y}
    (hy : IsNormal Y.S) (hq : QFactorial Y) (hl : IsCanonical L) (hp : PushesTo b L K)
    (hu : ∀ P, Exceptional b P → P = Q)
    (ho : ∀ t, ord Q (b.pull t) = ord E (a.pull t)) :
    ∃ G : Divisor Y, Completion (b.f ≫ π) L G ∧ G Q = 1 ∧ PushesTo b G C := by
  have hx := hc.2.1.2.1.1
  obtain ⟨H,hH,hcar,hpush⟩ := pullbackExists hx hy b _ hc.2.1.2.1.2.2
  have hsub : SubPair L (H-L) := ⟨hy,hl,by rw [add_sub_cancel]; exact hcar⟩
  have hpr : PullsTo b (K+C) (L+(H-L)) := by rw [add_sub_cancel]; exact hH
  have he := onExtraction hc.2.1.2.1 hw hd hsub hp hpr Q ho
  rw [sub_zero] at he
  have hr := pullClass hx hy hf hc.2.2 hpr (H := 0) (fun P => coeffZero b P)
  have hm : QCartier (L+(H-L)) := by
    obtain ⟨n,hn,ht,_⟩ := hr
    exact ⟨n,hn,by rwa [sub_zero] at ht⟩
  have hh : PushesTo b (H-L) C := by
    intro P F hF
    rw [Finsupp.sub_apply,hpush P F hF,hp P F hF,Finsupp.add_apply,add_sub_cancel_left]
  refine ⟨H-L,⟨rationalBoundary hl hm,crepantLC hc.2.1 hy hq hl hp ?_ hpr,hr⟩,he,hh⟩
  intro F
  by_cases hxF : Order.coheight (b.f F.val) = 1
  · let P : Prime X := ⟨_,hxF⟩
    rw [hh P F rfl]
    exact hc.2.1.1 P
  rw [hu F hxF,he]
  exact zero_le_one

set_option maxHeartbeats 1300000 in
theorem display (hp : p.Prime) (hr : InRange p X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim X.S ≤ n₀) (hf : Contraction π)
    (hq : QFactorial X) (hft : FanoType π) (h : Completion π K C)
    (hw : IsNormal W.S) (hd : LogDiscrepancy a K C E 0)
    (he : π (a.f E.val) = D.val) (hO : (O : Set U.S) = D.locusᶜ) :
    ∃ (Y : Variety k) (b : Modification Y X) (L G : Divisor Y) (S : Prime Y),
      QFactorial Y ∧ FanoType (b.f ≫ π) ∧ Completion (b.f ≫ π) L G ∧
      π (b.f S.val) = D.val ∧ G S = 1 ∧ PushesTo b G C ∧ IsIso (b.f ∣_ π ⁻¹ᵁ O) := by
  by_cases hh : Order.coheight (a.f E.val) = 1
  · let S : Prime X := ⟨_,hh⟩
    refine ⟨X,Resolution.identity X,K,C,S,hq,?_,?_,he,?_,?_,?_⟩
    · change FanoType (𝟙 _ ≫ π)
      rwa [Category.id_comp]
    · change Completion (𝟙 _ ≫ π) K C
      rwa [Category.id_comp]
    · simpa using onSource h.2.1.2.1 hw hd S rfl
    · intro P F he'
      exact congrArg C (Subtype.ext he')
    change IsIso ((𝟙 _) ∣_ π ⁻¹ᵁ O)
    infer_instance
  have hx := h.2.1.2.1.1
  obtain ⟨B,hk,_,ha⟩ := align hf hq h.2.1.2.1.2.1 hft
  obtain ⟨A,hA,hA',d,hd',hle⟩ := mixFano hf hq hk ha h hw hd
  let v : Place X := ⟨W,hw,a,E⟩
  obtain ⟨Y,b,L,F,hq',hk',hp',_,hpr,hex⟩ :=
    markedExtraction pr hd₀ K A hA {v} (by
      simp only [Finset.mem_singleton]; rintro _ rfl; exact ⟨hh,d,hd',hle⟩)
  obtain ⟨Q,hQ⟩ := hex.1 v (Finset.mem_singleton_self _)
  have hy := hk'.1.1
  have heQ := equalCenter (a := a) (b := b) hw hy E Q hQ
  have hexc : Exceptional b Q := by
    unfold Exceptional
    rwa [heQ]
  have hu (P : Prime Y) (hP : Exceptional b P) : P = Q := by
    obtain ⟨v',hv',hP'⟩ := hex.2 P hP
    obtain rfl := Finset.mem_singleton.mp hv'
    exact eqOfOrders (a := b) hy Q P fun t => (hP' t).trans (hQ t).symm
  obtain ⟨G,hG,hG',hpush⟩ := upCompletion hf h hw hd hy hq' hk'.1.2.1 hp' hu hQ
  refine ⟨Y,b,L,G,Q,hq',fanoLift hp hr hf hx hq' hk' hA' hpr,hG,
    by rw [heQ,he],hG',hpush,?_⟩
  have hη : genericPoint U.S ∈ O := by
    change genericPoint U.S ∈ (O : Set U.S)
    rw [hO]
    intro hη
    have h₁ := ((specializes_iff_mem_closure.mpr hη).antisymm (genericPoint_specializes _)).eq
    have h := D.property
    rw [h₁,show Order.coheight (genericPoint U.S) = 0 from Order.coheight_top _] at h
    exact zero_ne_one h
  obtain ⟨x,hx'⟩ := hf.2.2.1 (genericPoint U.S)
  apply isoOff b.f (NV.contractionOfModification b hx) hy (antiAmple b hx hy hq hq' Q hexc hu)
    _ ⟨x,show π x ∈ O from hx'.symm ▸ hη⟩
  intro P hP
  have hne : Q ≠ P := by
    rintro rfl
    change π (b.f Q.val) ∈ (O : Set U.S) at hP
    rw [heQ,he,hO] at hP
    exact hP (subset_closure (Set.mem_singleton _))
  simp [Prime.divisor,hne]

/-- Data for a normalized log canonical trace at the generic point
of the selected divisor on the base. -/
def Threshold (π : X.S ⟶ U.S) (D : Prime U) (K C : Divisor X) : Prop :=
  ∃ (F : Divisor X) (W : Variety k) (a : Modification W X) (E : Prime W),
    Completion π K F ∧ (∀ P, Horizontal π P → F P = C P) ∧ IsNormal W.S ∧
    LogDiscrepancy a K F E 0 ∧ π (a.f E.val) = D.val

def BaseSection (D : Prime U) : Prop :=
  ∀ (Y : Variety k) (g : Y.S ⟶ U.S), IsNormal Y.S → Contraction g →
    ∃ H : Divisor Y, BaseTwist g H ∧ 0 ≤ H ∧
      (∀ P : Prime Y, g P.val = D.val → 1 ≤ H P) ∧
      (∀ P : Prime Y, H P ≠ 0 → g P.val ∈ D.locus)

set_option maxHeartbeats 1000000 in
theorem specialize (hp : p.Prime) (hr : InRange p X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim X.S ≤ n₀) (hf : Contraction π)
    (hq : QFactorial X) (hft : FanoType π) (h : Threshold π D K C)
    (hb : BaseSection D) (hO : (O : Set U.S) = D.locusᶜ) :
    ∃ (Y : Variety k) (g : Y.S ⟶ U.S) (J G : Divisor Y) (S : Prime Y),
      Contraction g ∧ QFactorial Y ∧ FanoType g ∧ g ⁻¹' D.locus = S.locus ∧
      QRel g S.divisor 0 ∧ (∀ P, ¬Horizontal g P → G P = 0) ∧
      Comparison π O C g G ∧ LC J (S.divisor+G) := by
  obtain ⟨F,W,a,E,hF,hh,hw,hd,he⟩ := h
  obtain ⟨Y,b,L,G,S,hq',hft',hG,hs,h₁,hpush,hi⟩ :=
    display hp hr pr hd₀ hf hq hft hF hw hd he hO
  have hy := hG.2.1.2.1.1
  have hg := NV.contractionComp (NV.contractionOfModification b hF.2.1.2.1.1) hf
  obtain ⟨H,hH,hH',hle,hH''⟩ := hb Y (b.f ≫ π) hy hg
  refine reduceVertical hp ⟨hr.1,(Meeting.modificationDim b).trans_lt hr.2⟩
    pr ((Meeting.modificationDim b).le.trans hd₀) hg hq' hft' hG hs h₁ hH ?_ hH'' hO ?_
  · intro P
    by_cases hp : S = P
    · subst P; simpa [Prime.divisor] using hle S hs
    simpa [Prime.divisor,hp] using hH' P
  refine ⟨Y,b,Resolution.identity Y,hy,(Category.id_comp _).symm,hi,?_,?_⟩
  · change IsIso ((𝟙 _) ∣_ _)
    infer_instance
  intro T P Q hQ hP he
  have he' : T = Q := Subtype.ext he
  subst T
  rw [hpush P Q hP]
  exact hh P (by unfold Horizontal; rw [← hP]; exact hQ)

end BCHM.Bounded.Vertical
end
