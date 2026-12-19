module
public import BCHM.GeographySteps
public import BCHM.Bridge
public import BCHM.BasePointFreeStages
public import BCHM.Session4.ExPullback
public import BCHM.Session4.Lower
public import BCHM.Session5.Relative
public import BCHM.Session5.Ample
public import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.BBRestriction
import BCHM.Session1.FrameRelations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] {X U Y : Variety k}
  {π : X.S ⟶ U.S} {f : X.S ⟶ Y.S} {K B L D : Divisor X} {α : CurveClass X}

/-- The principal correction in rational linear descent may be absorbed
into the rational trivialization of the pulled back line bundle. -/
private theorem exactRestriction {P : Divisor Y} (h : BPF.QPull f D P) :
    ∃ (m : ℕ) (H : Divisor Y), 0 < m ∧ RestrictsCartier f H (m • D) := by
  obtain ⟨m,G,hm,hG,u,hu⟩ := h
  have h' : RestrictsCartier f 0 (m • D - G) := by
    have hd : Cartier (m • D - G) := fun _ => ⟨⊤,u,trivial,hu.1,fun Q _ => hu.2 Q⟩
    refine ⟨(restrict_zero f).1,hd,1,u,⟨⊤,trivial,one_ne_zero,by simp [ord]⟩,hu.1,
      fun Q => ⟨1,1,⟨⊤,trivial,one_ne_zero,by simp [ord]⟩,⟨1,by simp,map_one _⟩,
        one_ne_zero,by rw [mul_one,hu.2]⟩⟩
  exact ⟨m,m • P,hm,by simpa using restrict_add h' hG⟩

variable [IsAlgClosed k]

theorem positiveOnImage (hx : IsNormal X.S) (hf : Contraction f)
    {q : Y.S ⟶ U.S} (he : f ≫ q = π)
    {A : Divisor Y} (ha : AmpleCartier q A) (hr : RestrictsCartier f A D)
    (C : Curve X) (hv : C.Vertical π) (hn : ¬ C.Vertical f) : 0 < degree C D := by
  have hb : ∃ x y, (C.f ≫ f) x ≠ (C.f ≫ f) y := by
    simpa only [Scheme.Hom.comp_apply,Curve.Vertical,not_forall,ne_eq] using hn
  let T : Curve Y := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ f,
    by rw [Category.assoc,hf.1.2,C.overK],hb⟩
  have ht : T.Vertical q := by
    intro x y
    change (f ≫ q) (C.f x) = (f ≫ q) (C.f y)
    rw [he,hv]
  obtain ⟨G,hG⟩ := restrictCartier_exists hf.2.1 (C.f ≫ f) ha.1
  have hc : Restricts C.f D G :=
    ⟨1,fun _ => 1,fun _ => D,fun _ => G,fun _ => restrictCartierThrough hf.2.1 hr hG,
      by simp,by simp⟩
  have hT : Restricts T.f A G := ⟨1,fun _ => 1,fun _ => A,fun _ => G,fun _ => hG,by simp,by simp⟩
  obtain ⟨_,h₁,h₂⟩ := Geography.positiveDegree hf.2.1 A (ampleOfCartier ha)
  rw [(degreeRestriction C _ (realCartier hr.2.1) hx).2 _ hc,
    ← (degreeRestriction T _ (realCartier ha.1) hf.2.1).2 _ hT]
  exact h₁.trans_le (h₂ T ht)

private theorem rayValue
    (C : Curve X) (hc : OnRay α C.cls) (hd : RCartier D) (hz : α D = 0) : degree C D = 0 := by
  obtain ⟨s,_,he⟩ := hc
  simpa [Curve.cls,hd,hz] using congrFun he D

/-- Contract a ray exposed by a semiample rational Cartier class. -/
theorem contractSupport (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (hα : Extremal π α) (hL : QCartier L) (hs : SupportsRay π L α) (ha : SemiampleQ π L)
    (C : Curve X) (hv : C.Vertical π) (hr : OnRay α C.cls) :
    ∃ (Y : Variety k) (f : X.S ⟶ Y.S), ContractsRay π f α := by
  obtain ⟨Y,f,q,N,hf,hq,he,hN,hA⟩ := jointGenerated hπ hx 1 (fun _ => L) (fun _ => ha)
  obtain ⟨m,H,hm,hH,hres⟩ := clearOnJoint hx f q hf hq he 1 N (fun _ => L) L
    (fun i => ⟨(hN i).1,hL,(hN i).2⟩) hA hL (fun _ => 1) (fun _ => one_pos)
    (by simpa using RelLinEq.refl π L)
  have test (T : Curve X) : T.Vertical f ↔ T.Vertical π ∧ OnRay α T.cls := by
    constructor
    · intro ht
      have hv' : T.Vertical π := by
        rw [← he]
        exact fun x y => congrArg q (ht x y)
      have hQ : BPF.QPull f L ((m : ℝ)⁻¹ • H) := by
        refine ⟨m,m • L,hm,?_,1,one_ne_zero,fun P => by simp [ord]⟩
        rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm.ne')]
        exact hres
      exact ⟨hv',(hs.2 T.cls (curve_mem hv')).mp (by
        simpa [Curve.cls,hs.1.1] using BPF.degreeQPull hx hf.2.1 hL hQ T ht)⟩
    · rintro ⟨hv',hr'⟩
      by_contra ht
      have hp := positiveOnImage hx hf he hH hres T hv' ht
      have hz : degree T L = 0 := by
        simpa [Curve.cls,hs.1.1] using (hs.2 T.cls (curve_mem hv')).mpr hr'
      rw [← Nat.cast_smul_eq_nsmul ℝ,degree_smul hx T hs.1.1,hz,mul_zero] at hp
      exact lt_irrefl _ hp
  obtain ⟨A,hA',_⟩ := effectiveAmple hx hπ
  have hc := realCartier hA'.1
  have hm' := ampleOfCartier hA'
  have hp := (ampleConeCriterion π hπ hx A hc).mp hm' α hα.1 hα.2.1
  obtain ⟨_,hu,hb⟩ := Geography.positiveDegree hx A hm'
  refine ⟨Y,f,hf,⟨A,hc,?_,?_⟩,⟨q,hq,he⟩,test⟩
  · intro hn
    rw [NumEq,sub_zero] at hn
    exact (hu.trans_le (hb C hv)).ne' (hn.2 C ((test C).mpr ⟨hv,hr⟩))
  · intro D hd
    let t := α D / α A
    have heq : α (D - t • A) = 0 := by
      unfold t
      rw [sub_eq_add_neg,← neg_smul,cone_linear hx hd hc _ hα.1,neg_mul,
        div_mul_cancel₀ _ hp.ne',add_neg_cancel]
    have hr' := realSub hd (realSmul hc t)
    exact ⟨t,hr',fun T ht => rayValue T ((test T).mp ht).2 hr' heq⟩

theorem negativeRelative (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (hc : ContractsRay π f α) (hα : α ∈ Cone π)
    (hs : SupportsRay π L α) (hd : RCartier D) (ha : Ample π (L - D)) :
    Ample f (-D) := by
  have hr : RCartier (-D) := by simpa using realSmul hd (-1)
  have hzero : α L = 0 := (hs.2 α hα).mpr ⟨1,zero_le_one,(one_smul _ _).symm⟩
  refine (ampleConeCriterion f hc.1.1 hx _ hr).mpr fun β hβ hne => ?_
  have hβ' : β ∈ Cone π := by
    apply closure_mono _ hβ
    rintro γ ⟨r,T,c,ht,rfl⟩
    exact ⟨r,T,c,fun i => ⟨((hc.2.2.2 _).mp (ht i).1).1,(ht i).2⟩,rfl⟩
  rw [cone_eq hr (realSub hs.1.1 hd) (fun C hv => by
    rw [degreeNeg hx C hd,degreeSub hx C hs.1.1 hd,
      rayValue C ((hc.2.2.2 C).mp hv).2 hs.1.1 hzero,zero_sub]) hβ]
  exact (ampleConeCriterion π hπ hx _ (realSub hs.1.1 hd)).mp ha β hβ' hne

/-- Integral curve degrees make the hyperplane of zero classes rational.
Subtract an integral multiple of one ample class from each summand, then
use degree zero to see that the total correction vanishes. -/
theorem descendAlongRay (hx : IsNormal X.S) (hc : ContractsRay π f α)
    (C : Curve X) (hv : C.Vertical π) (hr : OnRay α C.cls)
    (desc : ∀ M, QCartier M → NumEq f M 0 → ∃ P, QCartier P ∧ BPF.QPull f M P)
    (hd : RCartier D) (hz : α D = 0) : Descent f D := by
  have hcf := (hc.2.2.2 C).mpr ⟨hv,hr⟩
  obtain ⟨H,hH,_⟩ := effectiveAmple hx hc.1.1
  obtain ⟨_,hδ,hpos⟩ := Geography.positiveDegree hx H (ampleOfCartier hH)
  have hp := hδ.trans_le (hpos C hcf)
  obtain ⟨m,hm⟩ := integralDegree hx C H hH.1
  have hm0 : (m : ℝ) ≠ 0 := hm ▸ hp.ne'
  have zero (M : Divisor X) (hM : QCartier M) (he : α M = 0) :
      ∃ (n : ℕ) (A : Divisor Y), 0 < n ∧ RestrictsCartier f A (n • M) := by
    have hnum : NumEq f M 0 := by
      rw [NumEq,sub_zero]
      exact ⟨realOfQ hM,fun T ht => rayValue T ((hc.2.2.2 T).mp ht).2 (realOfQ hM) he⟩
    obtain ⟨P,_,hP⟩ := desc M hM hnum
    exact exactRestriction hP
  refine ⟨?_,fun hq => zero D hq hz⟩
  have hD := rayValue C hr hd hz
  obtain ⟨r,c,A,hA,he⟩ := hd
  choose z hZ using fun i => integralDegree hx C (A i) (hA i)
  let W (i : Fin r) := m • A i + (-z i) • H
  have hW (i : Fin r) : Cartier (W i) := Comparison.cartierAdd
    (Comparison.cartierInt (hA i) _) (Comparison.cartierInt hH.1 _)
  have hz' (i) : α (W i) = 0 := by
    obtain ⟨t,ht,heq⟩ := hr
    have hpos' : t ≠ 0 := by
      intro ht0
      have eq := congrFun heq H
      simp [Curve.cls,realCartier hH.1,ht0] at eq
      exact hp.ne' eq
    have hval : degree C (W i) = 0 := by
      unfold W
      rw [← Int.cast_smul_eq_zsmul ℝ,← Int.cast_smul_eq_zsmul ℝ,
        linearDegree hx C _ _ _ (realSmul (realCartier (hA i)) _) (realCartier hH.1),
        degree_smul hx C (realCartier (hA i)),hZ i,hm,Int.cast_neg]
      ring
    have he' := congrFun heq (W i)
    simp only [Curve.cls,if_pos (realCartier (hW i)),Pi.smul_apply,smul_eq_mul,hval] at he'
    exact (mul_eq_zero.mp he'.symm).resolve_left hpos'
  choose n F hn hF using fun i => zero (W i) ⟨1,one_pos,by simpa using hW i⟩ (hz' i)
  let w (i) := (m : ℝ)⁻¹ * c i * (n i : ℝ)⁻¹
  refine ⟨_,r,w,F,fun i => n i • W i,hF,rfl,?_⟩
  have sumzero : ∑ i, c i * (z i : ℝ) = 0 := by
    rw [he,degree_sum hx C _ _ (fun i => realSmul (realCartier (hA i)) _)] at hD
    simpa only [degree_smul hx C (realCartier (hA _)),hZ] using hD
  have hsum : ∑ i, c i • W i = (m : ℝ) • D := by
    rw [he,Finset.smul_sum]
    simp only [W,← Int.cast_smul_eq_zsmul ℝ,smul_add,Finset.sum_add_distrib,
      Int.cast_neg,smul_neg,smul_smul,mul_neg,neg_smul,Finset.sum_neg_distrib,← Finset.sum_smul,
      sumzero,zero_smul,neg_zero,add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  rw [← inv_smul_smul₀ hm0 D,← hsum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (m : ℝ)⁻¹ • c i • W i = w i • n i • W i
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,smul_smul]
  unfold w
  rw [mul_assoc _ (n i : ℝ)⁻¹,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hn i).ne'),mul_one]

theorem lowerAtSupport {p : ℕ} [CharP k p] (hp : p.Prime) (hπ : ProjectiveOver π)
    (h : KltPair K B ∨ (QFactorial X ∧ Dlt K B)) (ha : Ample π (L - (K+B))) :
    ∃ G, KltPair K G ∧ Ample π (L - (K+G)) := by
  rcases h with h|⟨hf,h⟩
  · exact ⟨B,h,ha⟩
  obtain ⟨ε,hε,hopen⟩ := ampleOpen π hπ h.1.2.1.1 _ B ha (realCartierOfFactorial hf B)
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hε one_pos)
  refine ⟨_,shrinkDlt hp hf h (sub_nonneg.mpr (hs'.trans_le (min_le_right ..)).le)
    (sub_lt_self 1 hs),?_⟩
  rw [sub_smul,one_smul,show L - (K+(B-s • B)) = L - (K+B) + s • B by abel]
  exact hopen s (by rw [abs_of_pos hs]; exact hs'.trans_le (min_le_left ..))

end BCHM.Session4
end
end
