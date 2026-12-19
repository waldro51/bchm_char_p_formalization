module

public import BCHM.Session4.SolePlace
public import BCHM.Session4.Rational
public import BCHM.Session4.PointSystem
public import BCHM.Session4.FibrePrime
public import BCHM.Session4.BaseJets
public import BCHM.Session4.StageThresholdAmple
public import BCHM.Session4.StageDescend
import BCHM.Session4.StageEquivalence
public import BCHM.Session5.Vertices
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Regular
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
open BPF Session1 Session5 Dilution
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {π : X.S ⟶ U.S} {L K Δ : Divisor X} {R : BPF.Quotient π L}

private theorem reducedDomination {W : Variety k} {D : Divisor W}
    (h : ∀ x, SNCAt D x) (hb : ∀ P, D P ≤ 1) : ∃ A, ReducedSNC A ∧ D ≤ A := by
  let A : Divisor W := D.mapRange (fun c => if c = 0 then 0 else 1) (by simp)
  have he (P) : A P = if D P = 0 then 0 else 1 := rfl
  refine ⟨A,⟨fun P => by rw [he]; split <;> simp, fun x =>
    snc_of_subset A D (fun P hP hz => hP (by simp [he,hz])) x (h x)⟩,fun P => ?_⟩
  rw [he]
  split
  · exact le_of_eq ‹_›
  · exact hb P

/-- The minimum among the coefficients on the fixed resolution identifies
the unique unit coefficient of the new SNC subboundary. -/
theorem thresholdLift (h : SubPair K Δ) (Y : FibreResolution K Δ R)
    (hw : IsNormal Y.W.S) :
    ∃ M C : Divisor Y.W, PushesTo Y.a M K ∧ PullsTo Y.a (K+Δ) (M+C) ∧
      let B := C + (Y.G + (Y.c : ℝ) • Y.Z)
      SubLC M B ∧ (∀ x, SNCAt B x) ∧ (∀ P, B P = 1 ↔ P = Y.E) := by
  obtain ⟨M,⟨hm,hpush⟩,_⟩ := canonicalLift Y.a h.1 hw K h.2.1
  obtain ⟨D,hD,_,hj⟩ := pullbackExists h.1 hw Y.a _ h.2.2
  let C := D-M
  have he : M+C = D := by simp [C]
  let B := C + (Y.G + (Y.c : ℝ) • Y.Z)
  have hc (P : Prime Y.W) : LogDiscrepancy Y.a K Δ P (1-C P) := by
    refine ⟨M,hm,hpush,?_⟩
    rw [show 1 + M P - (1-C P) = D P by rw [← he,Finsupp.add_apply]; ring]
    exact hD P
  have hcoeff (P : Prime Y.W) : B P ≤ 1 ∧ (B P = 1 ↔ P = Y.E) := by
    obtain ⟨hle,hiff⟩ := Y.minimum P _ (hc P)
    simp only [B,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    rw [← hiff]
    exact ⟨by linarith,by constructor <;> intro ht <;> linarith⟩
  obtain ⟨V,hΔ,hGZ,hex,hstrict⟩ := Y.snc
  have hs : support B ⊆ V := by
    intro z hz
    obtain ⟨P,hP,hzP⟩ := Set.mem_iUnion₂.mp hz
    refine (closure_minimal (Set.singleton_subset_iff.mpr ?_) V.isClosed) hzP
    by_contra hn
    have hreg : ¬ Exceptional Y.a P := fun hh => hn
      (hex P hh (subset_closure (Set.mem_singleton _)))
    let Q : Prime X := ⟨_,not_not.mp hreg⟩
    have hzΔ : Δ Q = 0 := Finsupp.notMem_support_iff.mp (fun he' => hn
      (hΔ (Set.mem_iUnion₂.mpr ⟨Q,he',subset_closure (Set.mem_singleton _)⟩)))
    have hzG : Y.G P = 0 := Finsupp.notMem_support_iff.mp (fun he' => hn
      (hGZ (.inl (Set.mem_iUnion₂.mpr ⟨P,he',subset_closure (Set.mem_singleton _)⟩))))
    have hzZ : Y.Z P = 0 := Finsupp.notMem_support_iff.mp (fun he' => hn
      (hGZ (.inr (Set.mem_iUnion₂.mpr ⟨P,he',subset_closure (Set.mem_singleton _)⟩))))
    apply Finsupp.mem_support_iff.mp hP
    simp [B,C,hj Q P rfl,hpush Q P rfl,hzΔ,hzG,hzZ]
  have hsnc := fun x => sncAtOfStrictAt hw V B hs x (hstrict x)
  have hsub : SubPair M B :=
    ⟨hw,hm,realCartierOnRegular hw (fun x => (hsnc x).1) _⟩
  exact ⟨M,C,hpush,he.symm ▸ hD,(sncSubLC M B hsub hsnc).mpr (fun P => (hcoeff P).1),
    hsnc,fun P => (hcoeff P).2⟩

private theorem rationalSubtract {W : Variety k} {D F : Divisor W}
    (hD : RationalDiv D) (hF : RationalDiv F) : RationalDiv (D-F) := by
  intro P
  obtain ⟨d,hd⟩ := hD P
  obtain ⟨f,hf⟩ := hF P
  exact ⟨d-f,by rw [Finsupp.sub_apply,hd,hf,Rat.cast_sub]⟩

private theorem rationalScale {W : Variety k} {D : Divisor W}
    (hD : RationalDiv D) (c : ℚ) : RationalDiv ((c : ℝ) • D) := by
  intro P
  obtain ⟨d,hd⟩ := hD P
  exact ⟨c*d,by rw [Finsupp.smul_apply,smul_eq_mul,hd,Rat.cast_mul]⟩

private theorem linTranslate {W : Variety k} {D F A : Divisor W}
    (h : QLinEq D (F-A)) : QLinEq (A+D) F := by
  obtain ⟨n,hn,f,hf⟩ := h
  refine ⟨n,hn,f,?_⟩
  rwa [show n • (A+D) - n • F = n • D - n • (F-A) by rw [smul_add,smul_sub]; abel]

/-- Keep the ample perturbation on the fixed resolution and its image
on the original variety. The perturbation avoids the marked lc place. -/
theorem fibrePlaceWithAmple {p : ℕ} [CharP k p] (hp : p.Prime)
    (h : ReducedSetting π K Δ L) (R : BPF.Quotient π L)
    (hy : 2 ≤ topologicalKrullDim R.Y.S) (Y : FibreResolution K Δ R) :
    ∃ (hw : IsNormal Y.W.S) (m : ℕ) (Θ : Divisor X) (J : Divisor Y.W) (N : Divisor X),
      Δ ≤ Θ ∧ RationalDiv Θ ∧ OnlyPlace K Θ ⟨Y.W,hw,Y.a,Y.E⟩ ∧
      Exceptional Y.a Y.E ∧ Y.a.f Y.E.val ∈ R.I.support ∧ QLin (K+Θ) ((m+1) • L) ∧
      Ample (Y.a.f ≫ π) J ∧ J Y.E = 0 ∧ PushesTo Y.a J N ∧ N ≤ Θ := by
  obtain ⟨hu,hπ,hfac,hk,hΔ,hL,hn,ha⟩ := h
  have hx := hk.1.1
  have hreg : IsRegular Y.W.S := (isRegular_iff_regular_stalks _).mpr ⟨inferInstance,Y.smooth⟩
  have hw := isNormal_of_isRegular Y.W.S hreg
  have := finiteTypeStructure Y.W
  have hsm := smooth_of_isRegular_over_perfectField Y.W.toSpec hreg
  have hpj : ProjectiveOver (Y.a.f ≫ π) := ⟨IsProjectiveMorphism.comp Y.a.projective.1 hπ.1.1,
    by rw [Category.assoc,hπ.1.2,Y.a.projective.2]⟩
  have hpr := projectiveOfPoint hpj hu R.point
  obtain ⟨H,hH,_⟩ := effectiveAmple R.contraction.2.1 R.projective
  obtain ⟨F,hF⟩ := pullsReal Y.a hx hn.1
  obtain ⟨m,hm⟩ := thresholdAmple ⟨hu,hπ,hfac,hk,hΔ,hL,hn,ha⟩ Y F hF H hH (pointJets R H hH)
  let A := Y.G + (Y.c : ℝ) • Y.Z
  let D := Y.A + m • F
  have hpos : 0 ≤ A := add_nonneg Y.small.1
    (smul_nonneg (by exact_mod_cast Y.positive.1.le) (idealSupport hw Y.principalized).1)
  have hZ : Cartier Y.Z := by
    intro x
    obtain ⟨U,hx,t,_,he⟩ := Y.principalized x
    exact ⟨U.val,_,hx,he⟩
  have hrA : RationalDiv A := ratAdd (ratOfQC Y.small.2.1)
    (rationalScale (ratOfQC ⟨1,one_pos,by simpa using hZ⟩) _)
  have hrD : RationalDiv D := by
    have hq := qcOfRat hfac (ratAdd (ratOfCanonical hk.1.2.1) hΔ)
    have hY := ratOfQC (qCartierOfPull Y.a hx hw (hL.subDiv hq) Y.margin)
    have hF' := ratOfQC (qCartierOfPull Y.a hx hw hL hF)
    exact ratAdd hY (by simpa only [Rat.cast_natCast,Nat.cast_smul_eq_nsmul ℝ] using rationalScale hF' (m : ℚ))
  have hamb : Ample (Y.a.f ≫ π) (D-A) := by
    simpa only [D,A,sub_add_eq_sub_sub] using hm m le_rfl
  have hfree := freeOfRationalAmple hw hu hpj hamb (rationalSubtract hrD hrA)
  obtain ⟨M,C,hpush,hC,hlc,hs,hunit⟩ := thresholdLift hk.1 Y hw
  obtain ⟨U₀,hred,hle⟩ := reducedDomination hs hlc.bound
  obtain ⟨J,hJ,hJq,hlin,_,hlc',hnew,_,_⟩ :=
    smoothPerturbation hp hsm hpr M (C+A) U₀ (D-A) hred hlc hle hfree 1 one_pos
  rw [Rat.cast_one,one_smul] at hlin
  obtain ⟨n,hn',hlin'⟩ := linTranslate hlin
  let B := L-(K+Δ) + m • L
  have hB : RCartier B := realAdd (ampleReal ha)
    (by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact realSmul hn.1 _)
  have hD : PullsTo Y.a B D := by
    simpa only [Nat.cast_smul_eq_nsmul ℝ] using
      pullbackLinear Y.a _ _ _ _ Y.margin hF (m : ℝ)
  obtain ⟨G,hG,hGq,hlinG,hGr,hGP⟩ := descendRational hx hw hB hD (add_nonneg hpos hJ)
    (ratAdd hrA hJq) n hn' hlin'
  have hsub : SubPair K (Δ+G) :=
    ⟨hx,hk.1.2.1,by rw [← add_assoc]; exact realAdd hk.1.2.2 hGr⟩
  have hcrep : PullsTo Y.a (K+(Δ+G)) (M+((C+A)+J)) := by
    simpa only [add_assoc,one_smul] using pullbackLinear Y.a _ _ _ _ hC hGP 1
  have hsole := solePlace hp hsub (add_nonneg hk.2.1 hG) hlc hs hunit hJ hlc' hnew hpush hcrep
  obtain ⟨he,hmem⟩ := fibrePrimeExceptional hx R hy Y.a hw Y.principalized Y.positive.2
  have hJample : Ample (Y.a.f ≫ π) J := by
    apply ampleOfRealEquivalent hw hpj (realCartierOnRegular hw Y.smooth J) hamb
    obtain ⟨l,hl,u,hu⟩ := hlin
    refine ⟨1,fun _ => (l : ℝ)⁻¹,fun _ => l • J - l • (D-A),
      fun _ => principalTwist hu _,?_⟩
    rw [Fin.sum_univ_one,← smul_sub,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hl.ne'),one_smul]
  have hJE : J Y.E = 0 := by
    have hbound := hlc'.bound Y.E
    rw [Finsupp.add_apply,(hunit Y.E).mpr rfl] at hbound
    exact le_antisymm (by linarith only [hbound]) (hJ Y.E)
  obtain ⟨N,hN,_⟩ := pushforwardUnique Y.a hx hw J
  have hNΘ : N ≤ Δ+G := by
    intro Q
    obtain ⟨F,hF,_⟩ := Y.a.primeOver hx Q
    have hg := hGP.pushesTo hx hw Q F hF
    rw [Finsupp.add_apply,hN Q F hF] at hg
    rw [Finsupp.add_apply,← hg]
    exact (le_add_of_nonneg_left (show 0 ≤ A F from hpos F)).trans
      (le_add_of_nonneg_left (show 0 ≤ Δ Q from hk.2.1 Q))
  refine ⟨hw,m,Δ+G,J,N,le_add_of_nonneg_right hG,ratAdd hΔ hGq,hsole,he,hmem,?_,
    hJample,hJE,hN,hNΘ⟩
  obtain ⟨f,hf⟩ := hlinG
  refine ⟨n,hn',f,?_⟩
  rw [show n • (K+(Δ+G)) - n • ((m+1) • L) = n • G - n • B by
    unfold B; rw [add_smul,one_smul,← smul_sub,← smul_sub]; congr 1; abel]
  exact hf

/-- Apply the threshold estimate and perturb the residual ample divisor
upstairs. The exceptional coefficient is preserved exactly. -/
theorem fibrePlaceOfResolution {p : ℕ} [CharP k p] (hp : p.Prime)
    (h : ReducedSetting π K Δ L) (R : BPF.Quotient π L)
    (hy : 2 ≤ topologicalKrullDim R.Y.S) (Y : FibreResolution K Δ R) :
    ∃ (m : ℕ) (Θ : Divisor X) (v : Place X),
      Δ ≤ Θ ∧ RationalDiv Θ ∧ OnlyPlace K Θ v ∧ Exceptional v.a v.E ∧
      v.center ∈ R.I.support ∧ QLin (K+Θ) ((m+1) • L) := by
  obtain ⟨hw,m,Θ,_,_,hle,hΘ,hsole,he,hcentre,hlin,_,_,_,_⟩ :=
    fibrePlaceWithAmple hp h R hy Y
  exact ⟨m,Θ,⟨Y.W,hw,Y.a,Y.E⟩,hle,hΘ,hsole,he,hcentre,hlin⟩

end BCHM.Session4
end
end
