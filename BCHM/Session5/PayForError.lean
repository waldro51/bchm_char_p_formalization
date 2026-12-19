module

public import BCHM.Session5.DesMargin
public import BCHM.Session5.JointStein
public import BCHM.Dilution
import BCHM.Session1.JetLength
import BCHM.Session2.DilutionRegular
import BCHM.Session4.DirAmple
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Use part of the fixed very ample divisor for the numerical error.
First pay for the fixed effective error in a sub-klt pair. The remaining
ample divisor can vary, and is represented separately for each choice. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1 Session5
variable {k : Type u} [Field k] {X W U : Variety k} {π : X.S ⟶ U.S}
attribute [local instance] Variety.scalars

private theorem freeSpanned (hx : IsNormal X.S) {D : Divisor X} (hs : Spanned D) :
    ∃ M : Dilution.FreeSystem X, M.D = D := by
  choose s h using hs
  have := X.compact
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x => ((s x).nv : Set X.S)) (fun x => (s x).nv.isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,h x⟩)
  let J := I.image (fun x => (s x).f)
  have hsub : (J : Set X.F) ⊆ {f | IsSection D ⊤ 1 f} := by
    intro f hf
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hf
    apply (unroundedSectionTest _ _ _ _ (s x).ne).mpr
    exact fun P _ => by simpa only [Nat.cast_one,one_mul] using (s x).nn P
  refine ⟨⟨D,?_,Submodule.span k (J : Set X.F),?_,
    fun f hf => section_span_mem hx D f (Submodule.span_mono hsub hf),?_⟩,rfl⟩
  · intro x
    refine ⟨(s x).nv,(s x).f⁻¹,h x,inv_ne_zero (s x).ne,fun P hp => ?_⟩
    rw [ord,Scheme.ord_inv,Int.cast_neg]
    exact eq_neg_of_add_eq_zero_right ((s x).eq P hp)
  · exact Module.Finite.span_of_finite _ J.finite_toSet
  · intro x
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
    exact ⟨(s y).f,Submodule.subset_span (Finset.mem_image_of_mem _ hy),hxy⟩

private theorem freeTwist (hx : IsNormal X.S) {D : Divisor X} (hd : SemiampleQ π D) :
    ∃ F, Dilution.FreeRational F ∧ RelLinEq π F D := by
  obtain ⟨m,hm,hgen⟩ := hd
  obtain ⟨M,n,hM,hs⟩ := Session5.generatedTwist hx hgen
  obtain ⟨T,hT⟩ := freeSpanned hx hs
  let F := (m : ℝ)⁻¹ • (m • D + n • M)
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨F,⟨m,T,hm,?_⟩,?_⟩
  · unfold F
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hm']
    exact hT
  · have h : RelLinEq π (m • D + n • M) (m • D) := by
      simpa only [Nat.cast_smul_eq_nsmul,smul_zero,add_zero] using
        (RelLinEq.refl π (m • D)).add ((RelLinEq.ofTwist hM).smul (n : ℝ))
    have he := h.smul (m : ℝ)⁻¹
    rw [show (m : ℝ)⁻¹ • (m • D) = D by
      rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hm']] at he
    exact he

variable [IsAlgClosed k] {p : ℕ} [CharP k p]

private theorem subKltAmple (hp : p.Prime) {K B D : Divisor X}
    (hb : SubPair K B) (hk : Klt K B) (ha : Ample π D) :
    ∃ G, 0 ≤ G ∧ RelLinEq π G D ∧ Klt K (B+G) := by
  obtain ⟨n,w,A,hA,hD⟩ := Directed.semiample_of_ample hb.1 D ha
  choose F hf he using fun i => freeTwist hb.1 (hA i).2
  obtain ⟨G,hg,⟨r,c,P,hp',he'⟩,hlt,_⟩ :=
    Dilution.subKltPerturbation hp K B hb hk w (fun i => (hA i).1) F hf
  have h₁ : RelLinEq π G (∑ i, w i • F i) := by
    refine ⟨r,c,P,fun i => ?_,he'⟩
    obtain ⟨f,hf⟩ := hp' i
    exact principalTwist hf π
  have h₂ : RelLinEq π (∑ i, w i • F i) (∑ i, w i • A i) :=
    RelLinEq.sum _ (fun i => (he i).smul (w i))
  exact ⟨G,hg,h₁.trans (h₂.trans hD.symm),hlt⟩

private theorem subKltOpen (hp : p.Prime) {K B M : Divisor X}
    (h : SubPair K B) (hk : Klt K B) (hm : RCartier M) :
    ∃ t : ℝ, 0 < t ∧ Klt K (B + t • M) := by
  obtain ⟨W,a,L,G,H,hw,hl,hl',hg,hh,hs⟩ := Session3.resolvePencil hp h M hm
  obtain ⟨t,ht,hbound⟩ := Session3.upperPerturbation G H
  have hsub : SubPair K (B+t • M) :=
    ⟨h.1,h.2.1,by rw [← add_assoc]; exact realAdd h.2.2 (realSmul hm t)⟩
  have hpull : PullsTo a (K+(B+t • M)) (L+(G+t • H)) := by
    simpa only [add_assoc] using pullbackLinear a _ _ _ _ hg hh t
  refine ⟨t,ht,(kltOnResolution _ _ hsub a hw _ _ hl hl' hpull (hs t)).mpr fun P => ?_⟩
  exact hbound P (Klt.bound h hk a hw L G hl hl' hg P)

private theorem subKltLe {K A B : Divisor X} (h : SubPair K B)
    (hk : Klt K A) (hle : B ≤ A) : Klt K B := by
  intro T ht a
  obtain ⟨L,hL,hl,he⟩ := hk T ht a
  obtain ⟨D,hd,_⟩ := pullbackExists h.1 ht a _ h.2.2
  refine ⟨L,hL,hl,fun E => ?_⟩
  obtain ⟨d,hd',hlt⟩ := he E
  have hnon := (hd'.add_smul (hd E) (-1)).nonneg h.1
    (by rw [neg_one_smul,← sub_eq_add_neg,sub_nonneg]; exact add_le_add le_rfl hle)
  exact ⟨D E,hd E,by linarith⟩

private theorem crepantKlt {K B : Divisor X} {L Γ : Divisor W} (a : Modification W X)
    (h : KltPair K B) (h' : SubPair L Γ) (hl : PushesTo a L K)
    (hg : PullsTo a (K+B) (L+Γ)) : Klt L Γ := by
  intro Y hy b
  let c := Resolution.compose a b
  obtain ⟨M,hM,hmc,hval⟩ := h.2.2 Y hy c
  obtain ⟨N,⟨hN,hnb⟩,_⟩ := canonicalLift b h'.1 hy L h'.2.1
  have he : M = N := (canonicalLift c h.1.1 hy K h.1.2.1).unique ⟨hM,hmc⟩
    ⟨hN,PushesTo.compose (a := a) (b := b) (c := c) rfl h.1.1 h'.1 hl hnb⟩
  refine ⟨M,hM,he.symm ▸ hnb,fun E => ?_⟩
  obtain ⟨d,hd,hlt⟩ := hval E
  exact ⟨d,(pullThrough h.1.1 h'.1 hy b h.1.2.2 h'.2.2 hg E d).mpr hd,hlt⟩

private theorem ampleBox (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    {n : ℕ} (R : Fin n → Divisor X) (hR : ∀ i, RCartier (R i))
    (s : Finset (Fin n)) {A : Divisor X} (ha : Ample π A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : Fin n → ℝ, (∀ i, |r i| < δ) →
      Ample π (A - ∑ i ∈ s, r i • R i) := by
  induction s using Finset.induction_on generalizing A with
  | empty => exact ⟨1,one_pos,fun _ _ => by simpa using ha⟩
  | @insert j s hj ih =>
    let H := (1/2 : ℝ) • A
    have hH : Ample π H := scalePositive ha (by norm_num)
    have hh : H+H = A := by
      unfold H
      rw [← add_smul,show (1/2 : ℝ) + 1/2 = 1 by norm_num,one_smul]
    obtain ⟨δ,hδ,hs⟩ := ih hH
    obtain ⟨ε,hε,h⟩ := ampleOpen π hπ hx H _ hH (hR j)
    refine ⟨min δ ε,lt_min hδ hε,fun r hr => ?_⟩
    have he := h (-r j) (by rw [abs_neg]; exact (lt_min_iff.mp (hr j)).2)
    rw [neg_smul,← sub_eq_add_neg] at he
    have hf := addPositive hπ hx he (hs r (fun i => (lt_min_iff.mp (hr i)).1))
    rw [Finset.sum_insert hj,← hh]
    convert hf using 1
    abel

theorem paySmallErrorAny (hp : p.Prime) (hf : ProjectiveOver π) (a : Modification W X)
    (hw : Regular W) (K B I : Divisor X) (hk : KltPair K B) (hi : VeryAmple I)
    (he : 0 ≤ I) (hrsv : ∃ t : ℝ, 0 < t ∧ t • I ≤ B)
    (L Γ D H G : Divisor W) (hl : IsCanonical L) (hc : PushesTo a L K)
    (hg : 0 ≤ G) (hd : PullsTo a (K+B) D) (hb : L+Γ = D) (hh : PullsTo a I H)
    (n : ℕ) (R : Fin n → Divisor W) (hR : ∀ i, RCartier (R i)) :
    ∃ α δ : ℝ, 0 < α ∧ α • I ≤ B ∧ 0 < δ ∧
      ∀ (m ε : ℝ) (r : Fin n → ℝ) (M : Divisor W),
        0 < ε → ε < δ → (∀ i, |r i| < δ) →
        NumEq (a.f ≫ π) M (m • D + ∑ i, r i • R i) →
        ∃ J : Divisor W, 0 ≤ J ∧ RelLinEq (a.f ≫ π) (M+J) (m • D + α • H) ∧
          Klt L (Γ - α • H + J + ε • G) := by
  have hn := normalOfRegular hw
  have rc := Dilution.realCartierOnRegular hn hw
  have hpro : ProjectiveOver (a.f ≫ π) :=
    ⟨IsProjectiveMorphism.comp a.projective.1 hf.1,
      by rw [Category.assoc,hf.2,a.projective.2]⟩
  have hH := effectivePullback a hk.1.1 hn I H (realCartier hi.1) he hh
  obtain ⟨A,ha,hle⟩ := (birationalPositivity π hf hk.1.1 a hn I H (realCartier hi.1) hh).1.mp
    (show Big π I from ⟨_,hi.relative π,le_rfl⟩)
  let T := H-A
  have ht : 0 ≤ T := sub_nonneg.mpr hle
  have hsub (E) : SubPair L E := ⟨hn,hl,rc _⟩
  have hlt := crepantKlt a hk (hsub Γ) hc (hb.symm ▸ hd)
  obtain ⟨τ,hτ,hΓ⟩ := subKltOpen hp (hsub Γ) hlt (rc (T+G))
  obtain ⟨t,ht',hI⟩ := hrsv
  let α := min t τ
  have hα : 0 < α := lt_min ht' hτ
  obtain ⟨δ,hδ,hbox⟩ := ampleBox hpro hn R hR Finset.univ (scalePositive ha hα)
  refine ⟨α,min δ τ,hα,(smul_le_smul_of_nonneg_right (min_le_left _ _) he).trans hI,
    lt_min hδ hτ,fun m ε r M _ hε hr hm => ?_⟩
  let E := Γ - α • H + α • T + ε • G
  have hE : E ≤ Γ + τ • (T+G) := by
    rw [smul_add,← add_assoc]
    exact add_le_add (add_le_add (sub_le_self _ (smul_nonneg hα.le hH))
      (smul_le_smul_of_nonneg_right (min_le_right _ _) ht))
      (smul_le_smul_of_nonneg_right (lt_min_iff.mp hε).2.le hg)
  let F := m • D + α • A - M
  let P := α • A - ∑ i, r i • R i
  have hP : Ample (a.f ≫ π) P := hbox r (fun i => (lt_min_iff.mp (hr i)).1)
  have hnum : NumEq (a.f ≫ π) P F := by
    unfold NumEq at hm ⊢
    rw [show P-F = M-(m • D + ∑ i, r i • R i) by unfold P F; abel]
    exact hm
  have hF : Ample (a.f ≫ π) F := by
    apply (ampleConeCriterion _ hpro hn F (rc F)).mpr
    intro c hc hne
    rw [← cone_eq (rc P) (rc F) (fun _ hv => degree_eq hn (rc P) (rc F) hnum hv) hc]
    exact (ampleConeCriterion _ hpro hn P (rc P)).mp hP c hc hne
  obtain ⟨J,hJ,heq,hklt⟩ := subKltAmple hp (hsub E) (subKltLe (hsub E) hΓ hE) hF
  refine ⟨α • T + J,add_nonneg (smul_nonneg hα.le ht) hJ,heq.congrDiff ?_,?_⟩
  · unfold T F
    rw [smul_sub]
    abel
  · convert hklt using 1
    unfold E
    abel

theorem paySmallError (hp : p.Prime) (hf : ProjectiveOver π) (a : Modification W X)
    (hw : Regular W) (K B I : Divisor X) (hk : KltPair K B) (hi : VeryAmple I)
    (he : 0 ≤ I) (hrsv : ∃ t : ℝ, 0 < t ∧ t • I ≤ B)
    (L Γ D H G : Divisor W) (hl : IsCanonical L) (hc : PushesTo a L K)
    (hg : 0 ≤ G) (hd : PullsTo a (K+B) D) (hb : L+Γ = D) (hh : PullsTo a I H)
    (n : ℕ) (R : Fin n → Divisor W) (hR : ∀ i, RCartier (R i)) :
    ∃ α δ : ℝ, 0 < α ∧ α • I ≤ B ∧ 0 < δ ∧
      ∀ (m ε : ℝ) (r : Fin n → ℝ) (M : Divisor W),
        0 < m → 0 < ε → ε < δ → (∀ i, |r i| < δ) →
        NumEq (a.f ≫ π) M (m • D + ∑ i, r i • R i) →
        ∃ J : Divisor W, 0 ≤ J ∧ RelLinEq (a.f ≫ π) (M+J) (m • D + α • H) ∧
          Klt L (Γ - α • H + J + ε • G) := by
  obtain ⟨α,δ,ha,ha',hδ,h⟩ := paySmallErrorAny hp hf a hw K B I hk hi he hrsv
    L Γ D H G hl hc hg hd hb hh n R hR
  exact ⟨α,δ,ha,ha',hδ,fun m ε r M _ => h m ε r M⟩

end BCHM.NV
