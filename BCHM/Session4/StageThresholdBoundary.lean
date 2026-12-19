module

public import BCHM.Session4.InductionBound
public import BCHM.BasePointFreeStages
public import BCHM.Session4.StageThresholdRemainder
public import BCHM.Session4.StageRelativePull
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Regular
import BCHM.Session4.NonLocus
import BCHM.Session4.ExRationalLC
import BCHM.Session2.DilutionRegular
import BCHM.Session5.Vertices
import BCHM.Dilution
import BCHM.Session5.AmpleSums
import BCHM.Session4.Mobile
import BCHM.Session4.DirAmple
import BCHM.Session5.DesNef
import BCHM.Session3.ValRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import BCHM.Session4.StageDescend
import BCHM.Session1.SystemsOrders

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5 Bounded
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
variable {K Δ L J : Divisor X}

private theorem thresholdRatSub {Y : Variety k} {D F : Divisor Y}
    (hD : RationalDiv D) (hF : RationalDiv F) : RationalDiv (D-F) := by
  intro Q
  obtain ⟨d,hd⟩ := hD Q
  obtain ⟨f,hf⟩ := hF Q
  exact ⟨d-f,by rw [Finsupp.sub_apply,hd,hf,Rat.cast_sub]⟩

private theorem thresholdRatSmul {Y : Variety k} {D : Divisor Y}
    (hD : RationalDiv D) (a : ℚ) : RationalDiv ((a:ℝ) • D) := by
  intro Q
  obtain ⟨d,hd⟩ := hD Q
  exact ⟨a*d,by rw [Finsupp.smul_apply,smul_eq_mul,hd,Rat.cast_mul]⟩

private theorem thresholdRatPositivePart {Y : Variety k} {D : Divisor Y}
    (hD : RationalDiv D) : RationalDiv (D ⊔ 0) := by
  intro Q
  obtain ⟨d,hd⟩ := hD Q
  by_cases hc : 0 ≤ d
  · exact ⟨d,by rw [Finsupp.sup_apply,Finsupp.zero_apply,hd,
      max_eq_left (by exact_mod_cast hc)]⟩
  · exact ⟨0,by rw [Finsupp.sup_apply,Finsupp.zero_apply,hd,
      max_eq_right (by exact_mod_cast le_of_not_ge hc),Rat.cast_zero]⟩

/-- Choose a multiple in the original class, then dilute through that
multiple. The endpoint stays ample after changing representatives. -/
private theorem thresholdScalingDivisor [IsAlgClosed k] {p : ℕ} [CharP k p]
    (hp : p.Prime) (hπ : ProjectiveOver π) (hf : QFactorial X)
    {D : Divisor X} (h : Dlt K Δ) (ha : Ample π D) (hs : SemiampleQ π D) :
    ∃ (H : Divisor X) (v : ℝ), 0 ≤ H ∧ RelLinEq π H D ∧ RationalDiv H ∧
      0 < v ∧ Ample π (K+(Δ+H)+v • H) ∧
      ∀ t ∈ Set.Icc 0 v, Dlt K ((Δ+H)+t • H) ∧
        ∀ P, ((Δ+H)+t • H) P = 1 ↔ Δ P = 1 := by
  have hx := h.1.2.1.1
  obtain ⟨ε,hε,hopen⟩ := ampleOpen π hπ hx D (K+Δ+D) ha (realCartierOfFactorial hf _)
  obtain ⟨n,hn'⟩ := exists_nat_gt ε⁻¹
  have hn : 0 < (n : ℝ) := (inv_pos.mpr hε).trans hn'
  have hsmall : |(n : ℝ)⁻¹| < ε := by
    rw [abs_of_pos (inv_pos.mpr hn)]
    exact (inv_lt_comm₀ hn hε).mpr hn'
  have hu : Ample π (K+Δ+D+(n : ℝ) • D) := by
    simpa only [smul_add,smul_smul,mul_inv_cancel₀ hn.ne',one_smul,add_comm] using
      ampleScale (hopen _ hsmall) hn
  obtain ⟨H,hH,he,hr,_,hpert⟩ := Dilution.dltPerturbation hp π hπ K Δ D h
    (Directed.semiample_of_ample hx _ ha) (1+(n:ℚ)) (by positivity)
  refine ⟨H,n,hH,he,hr hs,hn,?_,?_⟩
  · apply ampleOfRealEquivalent hx hπ (realCartierOfFactorial hf _) hu
    rw [← add_assoc K Δ H]
    exact ((RelLinEq.refl π (K+Δ)).add he).add (he.smul _)
  intro t ht
  have ht' : 1+t ≤ ((1+(n:ℚ) : ℚ) : ℝ) := by
    rw [Rat.cast_add,Rat.cast_one,Rat.cast_natCast]
    exact add_le_add_right ht.2 _
  obtain ⟨hd,_,hflo⟩ := hpert (1+t) (add_nonneg zero_le_one ht.1) ht'
  simpa only [add_smul,one_smul,add_assoc] using And.intro hd hflo

set_option maxHeartbeats 2400000 in
theorem thresholdBoundaryWithFloor [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (m : ℚ) (h : RestrictionData π K Δ L J m)
    (T : Thresholds K Δ L J π) (E : Prime T.W) (he : E ∈ T.E) (hv : 0 < T.v E) :
    ∃ Ω P C M : Divisor T.W, Dlt T.K' Ω ∧ RationalDiv Ω ∧
      HasAmplePart (T.w.f ≫ π) Ω ∧ PullsTo T.w L M ∧
      QRel (T.w.f ≫ π) (T.K'+Ω) ((1+(m : ℝ)*T.level E) • M + P-C) ∧
      0 ≤ P ∧ 0 ≤ C ∧ PushesTo T.w P 0 ∧ (∀ F, P F ≠ 0 → C F = 0) ∧
      T.w.f '' support C = T.before (T.level E) ∧ Ω E = 1 ∧
      (∀ F, Exceptional T.w F → Ω F = 1) ∧ RationalDiv P ∧ RationalDiv C ∧
      (∀ F, Ω F = 1 ↔ Exceptional T.w F ∨ F = E ∨ C F ≠ 0) ∧
      (∀ F, Exceptional T.w F → F ≠ E → P F ≠ 0 ∨ C F ≠ 0) ∧ P E = 0 ∧ C E = 0 ∧ (∃ r : ℚ, T.level E = r) ∧
      ∃ (H : Divisor T.W) (v : ℝ), 0 ≤ H ∧ 0 < v ∧ Ample (T.w.f ≫ π) H ∧
        Ample (T.w.f ≫ π) (T.K'+Ω+v • H) ∧
        ∀ t ∈ Set.Icc 0 v, Dlt T.K' (Ω+t • H) ∧ H ≤ Fraction (Ω+t • H) := by
  obtain ⟨hred,hJ,hJe,_,A,hA,hAn,hJA⟩ := h
  obtain ⟨_,hπ,hf,hk,hΔ,hL,_,hLample⟩ := hred
  have hx := hk.1.1
  have hY : IsNormal T.W.S := isNormal_of_isRegular _
    ((isRegular_iff_regular_stalks _).mpr ⟨inferInstance,T.smooth⟩)
  have hYf : QFactorial T.W := fun D hD =>
    ⟨1,one_pos,by simpa using Graphs.Regular.integralCartier (X := T.W) T.smooth D hD⟩
  let f := T.w.f ≫ π
  have hproj : ProjectiveOver f := ⟨IsProjectiveMorphism.comp T.w.projective.1 hπ.1.1,
    by rw [Category.assoc,hπ.1.2,T.w.projective.2]⟩
  obtain ⟨B,hB,hBr,_⟩ := pullbackExists hx hY T.w (K+Δ) hk.1.2.2
  obtain ⟨M,hM,hMr,_⟩ := pullbackExists hx hY T.w L (qCartierReal hL)
  obtain ⟨N,hN,hNr,_⟩ := pullbackExists hx hY T.w A hAn.1
  have hNn : Nef f N := NV.nefAlong T.w hx hY f hproj π hπ.1 (𝟙 _) (Category.comp_id _) hAn hN
  have hBq := qCartierOfPull T.w hx hY (qcOfRat hf (ratAdd (ratOfCanonical hk.1.2.1) hΔ)) hB
  have hvq := ratOfQC (qCartierOfPull T.w hx hY hJ T.pull)
  have hMq := ratOfQC (qCartierOfPull T.w hx hY hL hM)
  have hNq := ratOfQC (qCartierOfPull T.w hx hY hA hN)
  have hAq := ratOfQC (qCartierOfPull T.w hx hY
    (qcOfRat hf (thresholdRatSub (ratOfQC hL) (ratAdd (ratOfCanonical hk.1.2.1) hΔ))) T.margin)
  let b := B-T.K'
  have hbq : RationalDiv b := thresholdRatSub (ratOfQC hBq) (ratOfCanonical T.canonical.1)
  have hdisc (Q : Prime T.W) (hQ : Q ∈ T.E) : T.a Q = 1-b Q := by
    apply discrepancyUnique hk.1 hY (T.discrepancy Q hQ)
    refine ⟨T.K',T.canonical.1,T.canonical.2,?_⟩
    rw [show 1+T.K' Q-(1-b Q) = B Q by
      dsimp [b]; ring]
    exact hB Q
  obtain ⟨β,hβ⟩ := hbq E
  obtain ⟨γ,hγ⟩ := T.small.1 E
  obtain ⟨v,hv'⟩ := hvq E
  let r : ℚ := (1-β-γ)/v
  have hr : T.level E = (r:ℝ) := by
    rw [Thresholds.level,hdisc E he,hβ,hγ,hv']
    push_cast [r]
    rfl
  have ht : 0 < T.level E := div_pos (sub_pos.mpr (T.small.2.2 E he).2) hv
  let b' := b+T.G+T.level E • T.v
  have hb'q : RationalDiv b' := by
    dsimp [b']; rw [hr]
    exact ratAdd (ratAdd hbq T.small.1) (thresholdRatSmul hvq r)
  have hv₀ (Q : Prime T.W) : 0 ≤ T.v Q := (T.pull Q).nonneg hx hJe
  have hg₀ (Q : Prime T.W) : 0 ≤ T.G Q := by
    by_cases hQ : Q ∈ T.E
    · exact (T.small.2.2 Q hQ).1.le
    · rw [← T.small.2.1,Finsupp.notMem_support_iff] at hQ
      exact hQ.ge
  have hstrict (Q : Prime T.W) (hq : ¬ Exceptional T.w Q) :
      b Q = Δ ⟨T.w.f Q.val,not_not.mp hq⟩ ∧ T.v Q = J ⟨T.w.f Q.val,not_not.mp hq⟩ := by
    let Q' : Prime X := ⟨T.w.f Q.val,not_not.mp hq⟩
    have h₁ := (hB.pushesTo hx hY) Q' Q rfl
    rw [Finsupp.add_apply,← T.canonical.2 Q' Q rfl] at h₁
    exact ⟨(sub_eq_iff_eq_add).mpr (h₁.trans (add_comm _ _)),
      (T.pull.pushesTo hx hY) Q' Q rfl⟩
  have hb'₀ (Q : Prime T.W) (hq : ¬ Exceptional T.w Q) : 0 ≤ b' Q := by
    simp only [b',Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    exact add_nonneg (add_nonneg ((hstrict Q hq).1.symm ▸ hk.2.1 _) (hg₀ Q))
      (mul_nonneg ht.le (hv₀ Q))
  have hb'out (Q : Prime T.W) (hQ : Q ∉ T.E) : b' Q = 0 := by
    have hqe : ¬ Exceptional T.w Q := fun h => hQ ((T.total Q).mpr (Or.inl h))
    let S : Prime X := ⟨T.w.f Q.val,not_not.mp hqe⟩
    have hs : (Δ+J) S = 0 := by
      by_contra hn
      exact hQ ((T.total Q).mpr (Or.inr ⟨S,rfl,hn⟩))
    have hb₀ : Δ S = 0 := by
      simp only [Finsupp.add_apply] at hs
      have h₁ : 0 ≤ Δ S := hk.2.1 S
      have h₂ : 0 ≤ J S := hJe S
      linarith only [h₁,h₂,hs]
    have hv₀' : J S = 0 := by simp only [Finsupp.add_apply,hb₀,zero_add] at hs; exact hs
    have hg₀' : T.G Q = 0 := Finsupp.notMem_support_iff.mp (T.small.2.1.symm ▸ hQ)
    have h₁ : b Q = Δ S := (hstrict Q hqe).1
    have h₂ : T.v Q = J S := (hstrict Q hqe).2
    simp [b',h₁,h₂,hb₀,hv₀',hg₀']
  let Λ : Divisor T.W := Finsupp.onFinset T.E
    (fun Q => if Exceptional T.w Q then 1 else min (b' Q) 1) (by
      intro Q hn
      by_contra hQ
      have hqe : ¬ Exceptional T.w Q := fun h => hQ ((T.total Q).mpr (Or.inl h))
      exact hn (by simp [hqe,hb'out Q hQ]))
  have hΛ (Q : Prime T.W) : Λ Q = if Exceptional T.w Q then 1 else min (b' Q) 1 := rfl
  have hΛ₀ : 0 ≤ Λ := fun Q => by
    rw [Finsupp.zero_apply,hΛ]
    split
    · exact zero_le_one
    · exact le_min (hb'₀ Q ‹_›) zero_le_one
  have hΛ₁ (Q : Prime T.W) : Λ Q ≤ 1 := by
    rw [hΛ]
    split
    · exact le_rfl
    · exact min_le_right _ _
  have hΛq : RationalDiv Λ := by
    intro Q
    by_cases hQ : Exceptional T.w Q
    · exact ⟨1,by simp [hΛ,hQ]⟩
    by_cases hle : b' Q ≤ 1
    · simpa [hΛ,hQ,min_eq_left hle] using hb'q Q
    · exact ⟨1,by simp [hΛ,hQ,min_eq_right (le_of_lt (lt_of_not_ge hle))]⟩
  have hsnc (x : T.W.S) : SNCAt Λ x :=
    Session4.snc_of_subset Λ _ (fun Q hQ => by
      have hmem : Q ∈ T.E :=
        Finsupp.support_onFinset_subset (Finsupp.mem_support_iff.mpr hQ)
      have hsum : ∑ P ∈ T.E, P.divisor Q = if Q ∈ T.E then (1 : ℝ) else 0 := by
        simp only [Prime.divisor,Finsupp.single_apply,Finset.sum_ite_eq']
      rw [Finset.sum_apply',hsum,if_pos hmem]
      exact one_ne_zero) x (T.snc x)
  have hsub : SubPair T.K' Λ :=
    ⟨hY,T.canonical.1,Dilution.realCartierOnRegular hY T.smooth _⟩
  have hdlt : Dlt T.K' Λ := ⟨⟨hΛ₀,(sncSubLC _ _ hsub hsnc).mpr hΛ₁⟩,
    ⊤,fun x _ => hsnc x,by intros; trivial⟩
  have hbE : b' E = 1 := by
    have h := div_mul_cancel₀ (T.a E - T.G E) hv.ne'
    rw [← Thresholds.level,hdisc E he] at h
    simp only [b',Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    linarith only [h]
  have hΛE : Λ E = 1 := by simp [hΛ,hbE]
  let P := (Λ-b') ⊔ 0
  let C := (b'-Λ) ⊔ 0
  have hP₀ : 0 ≤ P := le_sup_right
  have hC₀ : 0 ≤ C := le_sup_right
  have hPC : ∀ F, P F ≠ 0 → C F = 0 := by
    intro F h
    simp only [P,C,Finsupp.sup_apply,Finsupp.sub_apply,Finsupp.zero_apply] at h ⊢
    have hlt : 0 < Λ F - b' F := by
      by_contra! hle
      exact h (max_eq_right hle)
    exact max_eq_right (by linarith only [hlt])
  have hpush : PushesTo T.w P 0 := by
    intro Q F hF
    have hqe : ¬ Exceptional T.w F := by
      unfold Exceptional
      rw [hF]
      exact not_not_intro Q.property
    simp only [P,Finsupp.sup_apply,Finsupp.sub_apply,Finsupp.zero_apply,hΛ,if_neg hqe]
    apply max_eq_right
    exact sub_nonpos.mpr (min_le_left _ _)
  have hdiff : Λ = b'+P-C := by
    ext Q
    simp only [P,C,Finsupp.sup_apply,Finsupp.add_apply,Finsupp.sub_apply,Finsupp.zero_apply]
    rcases le_total (Λ Q) (b' Q) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
      ring
  have singleEqual (Q : Prime T.W) (hQ : b' Q = 1) : Q = E := by
    have hmem : Q ∈ T.E := by
      by_contra h
      rw [hb'out Q h] at hQ
      exact zero_ne_one hQ
    have hcalc : T.level E * T.v Q = T.a Q - T.G Q := by
      have h := hdisc Q hmem
      simp only [b',Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hQ
      linarith
    have hpos : 0 < T.v Q := by
      apply pos_of_mul_pos_right (a := T.level E) _ ht.le
      rw [hcalc]
      exact sub_pos.mpr (T.small.2.2 Q hmem).2
    have heq : T.level Q = T.level E := by
      rw [Thresholds.level,← hcalc,mul_div_cancel_right₀ _ hpos.ne']
    exact T.distinct Q hmem E he hpos hv heq
  have hC : C = T.remainder E := by
    ext Q
    simp only [C,Finsupp.sup_apply,Finsupp.sub_apply,Finsupp.zero_apply,Thresholds.remainder,
      Finsupp.onFinset_apply]
    by_cases hQ : Q ∈ T.E
    · rw [if_pos hQ]
      have heq : b' Q - 1 = T.G Q + T.level E * T.v Q - T.a Q := by
        rw [hdisc Q hQ]
        simp only [b',Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
        ring
      rw [← heq,hΛ]
      by_cases hqe : Exceptional T.w Q
      · rw [if_pos hqe]
      rw [if_neg hqe]
      rcases le_total (b' Q) 1 with h | h
      · rw [min_eq_left h,sub_self,max_self,max_eq_right (sub_nonpos.mpr h)]
      · rw [min_eq_right h]
    · have hqe : ¬ Exceptional T.w Q := fun h => hQ ((T.total Q).mpr (Or.inl h))
      simp [hQ,hΛ,hqe,hb'out Q hQ]
  let D := T.A-T.G+T.level E • N
  have hN' : Nef f (T.level E • N) := by
    apply (nefCurveCriterion f hproj hY _ (realSmul hNr _)).mpr
    intro Q hQ
    rw [degree_smul hY Q hNr]
    exact mul_nonneg ht.le ((nefCurveCriterion f hproj hY _ hNr).mp hNn Q hQ)
  have hD : Ample f D := ampleAddNef f hproj hY _ _ T.ample hN'
  have hDq : RationalDiv D := by
    dsimp [D]; rw [hr]
    exact ratAdd (thresholdRatSub hAq T.small.1) (thresholdRatSmul hNq r)
  have hDsemi : SemiampleQ f D := by
    obtain ⟨d,hd,ha⟩ := ampleMultiple hDq hD
    obtain ⟨n,hn,hg⟩ := Directed.ample_multiple hY _ ha
    exact ⟨n*d,Nat.mul_pos hn hd,by simpa only [mul_smul] using hg⟩
  obtain ⟨H,v₀,hH₀,hHe,hHrat,hv₀',hupper,hpert⟩ :=
    thresholdScalingDivisor hp hproj hYf hdlt hD hDsemi
  let Ω := Λ+H
  obtain ⟨hΩ,hflo⟩ := hpert 0 ⟨le_rfl,hv₀'.le⟩
  have hΩd : Dlt T.K' Ω := by simpa [Ω] using hΩ
  have hflo' (Q : Prime T.W) : Ω Q = 1 ↔ Λ Q = 1 := by simpa [Ω] using hflo Q
  have hHamp := ampleOfRealEquivalent hY hproj (qCartierReal (qcOfRat hYf hHrat)) hD hHe
  have hfloor : Floor Ω = Floor Λ := by
    ext Q
    simp [Floor,hflo' Q]
  have hΛfloor : Floor Λ ≤ Λ := by
    intro Q
    by_cases h : Λ Q = 1
    · simp [Floor,h]
    · simpa [Floor,h] using hΛ₀ Q
  have hΩamp : HasAmplePart f Ω := by
    refine ⟨H,qcOfRat hYf hHrat,hHamp,hH₀,?_⟩
    rw [hfloor,le_sub_iff_add_le]
    simpa [Ω,add_comm] using add_le_add_right hΛfloor H
  have hMsum : B+T.A = M := by
    have h : PullsTo T.w ((K+Δ)+(L-(K+Δ))) (B+T.A) := by
      simpa only [one_smul] using pullbackLinear T.w _ _ _ _ hB T.margin 1
    rw [show K+Δ+(L-(K+Δ)) = L by abel] at h
    exact samePullback T.w hx hY (qCartierReal hL) h hM
  have hJrel : RelLinEq f T.v ((m:ℝ) • M-N) :=
    pullRelative T.w hx hY (qCartierReal hJ) (realSub (realSmul (qCartierReal hL) _) hAn.1)
      T.pull (pullsSub T.w (pullsSmul T.w hM (m:ℝ)) hN) (realOfQRel hJA)
  have hΛeq : T.K'+Λ = B+T.G+T.level E • T.v+P-C := by
    rw [hdiff]
    dsimp [b',b]
    abel
  have hrel : RelLinEq f (T.K'+Ω) ((1+(m:ℝ)*T.level E) • M+P-C) := by
    have h := (RelLinEq.refl f (T.K'+Λ)).add hHe
    apply (show RelLinEq f (T.K'+Ω) (T.K'+Λ+D) by simpa [Ω,add_assoc] using h).trans
    apply (hJrel.smul (T.level E)).congrDiff
    rw [hΛeq,← hMsum]
    dsimp [D]
    module
  have hΩq := ratAdd hΛq hHrat
  have htarget : RationalDiv ((1+(m:ℝ)*T.level E) • M+P-C) := by
    rw [hr,← Rat.cast_mul,← Rat.cast_one,← Rat.cast_add]
    exact thresholdRatSub
      (ratAdd (thresholdRatSmul hMq (1+m*r)) (thresholdRatPositivePart (thresholdRatSub hΛq hb'q)))
      (thresholdRatPositivePart (thresholdRatSub hb'q hΛq))
  refine ⟨Ω,P,C,M,hΩd,hΩq,hΩamp,hM,
    qRelOfReal (ratAdd (ratOfCanonical T.canonical.1) hΩq) htarget hrel,
    hP₀,hC₀,hpush,hPC,?_,(hflo' E).mpr hΛE,?_,
    thresholdRatPositivePart (thresholdRatSub hΛq hb'q),
    thresholdRatPositivePart (thresholdRatSub hb'q hΛq),?_,?_,?_,?_,⟨r,hr⟩,H,v₀,hH₀,hv₀',hHamp,hupper,?_⟩
  · rw [hC]
    exact T.remainderImage E he hv
  · intro Q hQ
    exact (hflo' Q).mpr (by simp [hΛ,hQ])

  · intro Q
    rw [hflo']
    by_cases hQ : Exceptional T.w Q
    · simp [hΛ,hQ]
    simp only [hΛ,hQ,ite_false,false_or]
    constructor
    · intro hup
      have hB' : 1 ≤ b' Q := min_eq_right_iff.mp hup
      rcases lt_or_eq_of_le hB' with hlt|heq
      · refine .inr ?_
        simp only [C,Finsupp.sup_apply,Finsupp.sub_apply,Finsupp.zero_apply,hΛ,hQ,ite_false,hup]
        exact (lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_left _ _)).ne'
      · exact .inl (singleEqual Q heq.symm)
    · rintro (rfl|hne)
      · simpa only [hΛ,hQ,ite_false] using hΛE
      apply min_eq_right
      by_contra! hlt
      exact hne (by simp [C,Finsupp.sup_apply,Finsupp.sub_apply,hΛ,hQ,
        min_eq_left hlt.le])
  · intro Q hQ hne
    by_contra! hh
    have h := congrArg (fun D : Divisor T.W => D Q) hdiff
    simp only [Finsupp.sub_apply,Finsupp.add_apply,hh.1,hh.2,add_zero,sub_zero,hΛ,if_pos hQ] at h
    exact hne (singleEqual Q h.symm)
  · simp [P,Finsupp.sup_apply,Finsupp.sub_apply,hΛE,hbE]
  · simp [C,Finsupp.sup_apply,Finsupp.sub_apply,hΛE,hbE]

  · intro t ht
    obtain ⟨hd,hf⟩ := hpert t ht
    refine ⟨hd,?_⟩
    have he : Fraction (Ω+t • H) = (Ω+t • H) - Floor (Ω+t • H) := by
      ext Q
      simp only [Fraction,Floor,Finsupp.filter_apply,Finsupp.sub_apply,Finsupp.mapRange_apply]
      by_cases h : (Ω+t • H) Q = 1 <;> simp only [h,ne_eq,not_true_eq_false,not_false_eq_true,
        ite_true,ite_false,sub_self,sub_zero]
    have hfl : Floor (Ω+t • H) = Floor Λ := by
      ext Q
      simp only [Floor,Finsupp.mapRange_apply,hf Q,Ω]
    rw [he,hfl,le_sub_iff_add_le]
    apply le_trans _ (le_add_of_nonneg_right (smul_nonneg ht.1 hH₀))
    simpa [Ω,add_comm] using add_le_add_right hΛfloor H

theorem thresholdBoundaryProof [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (m : ℚ) (h : RestrictionData π K Δ L J m)
    (T : Thresholds K Δ L J π) (E : Prime T.W) (he : E ∈ T.E) (hv : 0 < T.v E) :
    ∃ Ω P C M : Divisor T.W, Dlt T.K' Ω ∧ RationalDiv Ω ∧
      HasAmplePart (T.w.f ≫ π) Ω ∧ PullsTo T.w L M ∧
      QRel (T.w.f ≫ π) (T.K'+Ω) ((1+(m : ℝ)*T.level E) • M + P-C) ∧
      0 ≤ P ∧ 0 ≤ C ∧ PushesTo T.w P 0 ∧ (∀ F, P F ≠ 0 → C F = 0) ∧
      T.w.f '' support C = T.before (T.level E) ∧ Ω E = 1 ∧
      (∀ F, Exceptional T.w F → Ω F = 1) := by
  obtain ⟨Ω,P,C,M,hd,hr,ha,hm,hl,hP,hC,hp,hdj,hi,hE,hex,_,_,_,_,_,_,_⟩ :=
    thresholdBoundaryWithFloor hp m h T E he hv
  exact ⟨Ω,P,C,M,hd,hr,ha,hm,hl,hP,hC,hp,hdj,hi,hE,hex⟩

-- @supports bpf:restriction
-- @proof bpf:thresholdBoundary | 9707 | hard
/-- At the selected threshold the diluted ample representative yields a
dlt boundary. Its adjoint splits into the scaled weight, an exceptional
positive part, and the negative remainder from all earlier thresholds. -/
theorem thresholdBoundary [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (m : ℚ) (h : RestrictionData π K Δ L J m)
    (T : Thresholds K Δ L J π) (E : Prime T.W) (he : E ∈ T.E) (hv : 0 < T.v E) :
    ∃ Ω P C M : Divisor T.W, Dlt T.K' Ω ∧ RationalDiv Ω ∧
      HasAmplePart (T.w.f ≫ π) Ω ∧ PullsTo T.w L M ∧
      QRel (T.w.f ≫ π) (T.K'+Ω) ((1+(m : ℝ)*T.level E) • M + P-C) ∧
      0 ≤ P ∧ 0 ≤ C ∧ PushesTo T.w P 0 ∧ (∀ F, P F ≠ 0 → C F = 0) ∧
      T.w.f '' support C = T.before (T.level E) ∧ Ω E = 1 ∧
      (∀ F, Exceptional T.w F → Ω F = 1) := by
  exact thresholdBoundaryProof hp m h T E he hv

end BCHM.BPF
end
