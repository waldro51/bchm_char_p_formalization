module

public import BCHM.Session4.InductionBound
public import BCHM.BasePointFreeStages
import BCHM.Session4.StageIdeal
import BCHM.Session4.StageThresholdOrder
import BCHM.Session4.StageThresholdBuild
import BCHM.Session4.NonLocus
import BCHM.Session2.ChartOpen
import BCHM.Session3.ValRegular
import BCHM.Session5.Vertices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import BCHM.Session4.StageDescend
import BCHM.Session1.SystemsOrders
import BCHM.Session2.DilutionRegular
import BCHM.Session4.Perturb
import BCHM.Session2.ResolutionLocus
import BCHM.Session1.Linear

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {K Δ L : Divisor X}

private theorem quotientFibreSupport (R : Quotient π L) (w : R.W.S) :
    R.a.f w ∈ R.I.support ↔ R.b w = R.z := by
  have h := congrArg Scheme.IdealSheafData.support R.fibre
  rw [Scheme.IdealSheafData.support_comap,Scheme.IdealSheafData.support_comap] at h
  have h' := congrArg (fun C : Closeds R.W.S => (C : Set R.W.S)) h
  change R.a.f ⁻¹' (R.I.support : Set X.S) =
    R.b ⁻¹' ((PointIdeal R).support : Set R.Y.S) at h'
  rw [PointIdeal,Scheme.IdealSheafData.coe_support_vanishingIdeal] at h'
  exact Set.ext_iff.mp h' w

private theorem quotientFibreProper (R : Quotient π L)
    (hy : 2 ≤ topologicalKrullDim R.Y.S) : R.I.support ≠ ⊤ := by
  intro h
  have : Subsingleton R.Y.S := ⟨fun y z => by
    obtain ⟨w,rfl⟩ := R.contraction.2.2.1 y
    obtain ⟨v,rfl⟩ := R.contraction.2.2.1 z
    have h₁ := (quotientFibreSupport R w).mp (by rw [h]; trivial)
    have h₂ := (quotientFibreSupport R v).mp (by rw [h]; trivial)
    exact h₁.trans h₂.symm⟩
  have hdim := topologicalKrullDim_zero_of_discreteTopology R.Y.S
  have h2 : ¬ (2 : WithBot ℕ∞) ≤ 0 := by decide
  exact h2 (hy.trans hdim)

private theorem firstPositiveThreshold {W : Variety k} (S : Finset (Prime W))
    (G Z : Divisor W) (d : Prime W → ℝ)
    (hZ : 0 ≤ Z) (hR : RationalDiv Z) (hG : RationalDiv G)
    (hD : ∀ Q, ∃ t : ℚ, d Q = (t : ℝ))
    (hpos : ∀ Q, G Q < d Q) (hs : S = Z.support) (hne : S.Nonempty)
    (hsep : ∀ P ∈ S, ∀ Q ∈ S,
      (d P-G P)/Z P = (d Q-G Q)/Z Q → P = Q) :
    ∃ E : Prime W, ∃ c : ℚ, 0 < c ∧ 0 < Z E ∧
      ∀ Q, G Q + (c : ℝ)*Z Q ≤ d Q ∧ (G Q + (c : ℝ)*Z Q = d Q ↔ Q = E) := by
  obtain ⟨E,hE,hmin⟩ := Finset.exists_min_image S (fun Q => (d Q-G Q)/Z Q) hne
  have hz (P : Prime W) (hP : P ∈ S) : 0 < Z P :=
    lt_of_le_of_ne (hZ P) (Ne.symm (Finsupp.mem_support_iff.mp (hs ▸ hP)))
  obtain ⟨r,hr⟩ := hD E
  obtain ⟨g,hg⟩ := hG E
  obtain ⟨z,hzq⟩ := hR E
  let c : ℚ := (r-g)/z
  have hc : (c : ℝ) = (d E-G E)/Z E := by
    simp only [c,Rat.cast_div,Rat.cast_sub,hr,hg,hzq]
  have hcp : 0 < (c : ℝ) := hc.symm ▸ div_pos (sub_pos.mpr (hpos E)) (hz E hE)
  refine ⟨E,c,by exact_mod_cast hcp,hz E hE,fun Q => ?_⟩
  by_cases hQ : Q ∈ S
  · have hle := (le_div_iff₀ (hz Q hQ)).mp (hc.trans_le (hmin Q hQ))
    refine ⟨by linarith,?_⟩
    constructor
    · intro he
      apply hsep Q hQ E hE
      rw [← hc,div_eq_iff (hz Q hQ).ne']
      linarith
    · intro e
      subst Q
      have he := (div_eq_iff (hz E hE).ne').mp hc.symm
      linarith
  · have hzero : Z Q = 0 := Finsupp.notMem_support_iff.mp (hs ▸ hQ)
    have hne : Q ≠ E := fun e => hQ (e.symm ▸ hE)
    simpa only [hzero,mul_zero,add_zero,(hpos Q).ne,hne,iff_self,and_true] using (hpos Q).le

theorem uniqueMinimumProof [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (h : ReducedSetting π K Δ L) (R : Quotient π L)
    (hy : 2 ≤ topologicalKrullDim R.Y.S) : Nonempty (FibreResolution K Δ R) := by
  obtain ⟨_,hc,hq,hk,hΔ,_,_,hamp⟩ := h
  have hx := hk.1.1
  let B : Closeds X.S := ⟨support Δ,isClosedDivisorSupport _⟩
  have hB : B ≠ ⊤ := fun e => genericOutside Δ (by
    change genericPoint X.S ∈ B
    rw [e]; trivial)
  let M : Markings X :=
    ⟨{B},fun s hs => (Finset.mem_singleton.mp hs).symm ▸ hB,
      {R.I},fun I hI => (Finset.mem_singleton.mp hI).symm ▸ quotientFibreProper R hy,
      {⟨R.W,R.a⟩},∅,by simp⟩
  have hM : B ≤ M.closedUnion := by simp [M,Markings.closedUnion]
  have hMI : R.I.support ≤ M.closedUnion := by simp [M,Markings.closedUnion]
  have hgood : M.GoodOn ⊥ := by
    simp [M,Markings.GoodOn]
    exact Resolution.iso_of_local R.a.f ⊥ (by simp)
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨W,w,_,hw,hdom,_,hinv,⟨D,hD,hbad,hstrict⟩,F,hFc,hFe,hFa,hFs⟩ :=
    simultaneousResolution (RingHom.Finite.of_surjective _ (surjective_frobenius k p)) hx M ⊥ hgood
  obtain ⟨f,hf⟩ := hdom ⟨R.W,R.a⟩ (Finset.mem_singleton_self _)
  obtain ⟨b,rfl⟩ := Comparison.Refinement.factor w R.a f hf
  have hreg : Regular W := fun x => (hstrict x).1
  obtain ⟨Z,hZ⟩ := idealDivisorExists (R.I.comap w.f) (hinv R.I (Finset.mem_singleton_self _))
  obtain ⟨hZe,hZsup⟩ := idealSupport hw hZ
  have hZC : Cartier Z := by
    intro x
    obtain ⟨U,hx,t,_,he⟩ := hZ x
    exact ⟨U.val,_,hx,he⟩
  obtain ⟨K',⟨hK',hpush⟩,_⟩ := canonicalLift w hx hw K hk.1.2.1
  obtain ⟨m,hm,hKΔ⟩ := Session5.qcOfRat hq (Session5.ratAdd (Session5.ratOfCanonical hk.1.2.1) hΔ)
  obtain ⟨B',hB',_,_⟩ := pullbackExists hx hw w (K+Δ) hk.1.2.2
  have hB'rat := Session5.ratOfQC (qCartierOfPull w hx hw ⟨m,hm,hKΔ⟩ hB')
  obtain ⟨A,hA,_,_⟩ := pullbackExists hx hw w (L-(K+Δ)) (ampleReal hamp)
  have hc' : ProjectiveOver (w.f ≫ π) := ⟨IsProjectiveMorphism.comp w.projective.1 hc.1.1,
    by rw [Category.assoc,hc.1.2,w.projective.2]⟩
  let C := B'-K'
  have hC : K'+C = B' := by dsimp [C]; abel
  have hC' : PullsTo w (K+Δ) (K'+C) := hC.symm ▸ hB'
  let d (P : Prime W) : ℝ := 1-C P
  have hpos (P : Prime W) : 0 < d P := sub_pos.mpr
    (crepantBoundaryBelowOne hk w hw hK' hpush hC' P)
  have hlog (P : Prime W) : LogDiscrepancy w K Δ P (d P) := by
    refine ⟨K',hK',hpush,?_⟩
    have he : 1+K' P-d P = B' P := by simp only [d,C,Finsupp.sub_apply]; ring
    rw [he]
    exact hB' P
  have hrat (P : Prime W) : ∃ t : ℚ, d P = (t : ℝ) := by
    obtain ⟨r,hr⟩ := hB'rat P
    obtain ⟨s,hs⟩ := Session5.ratOfCanonical hK' P
    exact ⟨1-(r-s),by simp only [d,C,Finsupp.sub_apply,hr,hs,Rat.cast_sub,Rat.cast_one]⟩
  let E := F.support ∪ Z.support
  have hRC (Q : Prime W) (_ : Q ∈ E) : RCartier Q.divisor :=
    Dilution.realCartierOnRegular hw hreg _
  obtain ⟨G₀,hG₀r,hG₀s,hG₀non,hG₀lt,hG₀A⟩ := controlledExceptionalPerturbation
    w hx hw hc.1 (L-(K+Δ)) hamp A F hA hFe hFc hFa E d (fun Q _ => hpos Q)
  obtain ⟨G,hGr,hGA,hGin,hGout,hGsep⟩ := separatedPerturbation hw hc' E hRC A G₀ hG₀r hG₀A d Z
    (fun Q hQ => ⟨hG₀non Q,hG₀lt Q hQ⟩)
  have hGzero (Q : Prime W) (hQ : Q ∉ E) : G Q = 0 := by
    rw [hGout Q hQ]
    apply Finsupp.notMem_support_iff.mp
    rw [hG₀s]
    exact fun hQ' => hQ (Finset.mem_union_left _ hQ')
  have hGe : 0 ≤ G := fun Q => by
    by_cases hQ : Q ∈ E
    · exact ((hG₀non Q).trans_lt (hGin Q hQ).1).le
    · exact (hGzero Q hQ).ge
  have hGbound (Q : Prime W) : G Q < d Q := by
    by_cases hQ : Q ∈ E
    · exact (hGin Q hQ).2
    · rw [hGzero Q hQ]; exact hpos Q
  have hZne : Z.support.Nonempty := by
    obtain ⟨w₁,hw₁⟩ := R.contraction.2.2.1 R.z
    obtain ⟨x,hx₁⟩ := Resolution.surjective w (R.a.f w₁)
    have hx₂ : x ∈ support Z := by
      rw [hZsup,Scheme.IdealSheafData.support_comap]
      change w.f x ∈ R.I.support
      rw [hx₁]
      exact (quotientFibreSupport R w₁).mpr hw₁
    obtain ⟨Q,hQ,_⟩ := Set.mem_iUnion₂.mp hx₂
    exact ⟨Q,hQ⟩
  have hzs (P : Prime W) (hP : P ∈ Z.support) : 0 < Z P :=
    lt_of_le_of_ne (hZe P) (Ne.symm (Finsupp.mem_support_iff.mp hP))
  obtain ⟨Q,c,hc0,hQ,hm⟩ := firstPositiveThreshold Z.support G Z d hZe
    (Session5.ratOfQC ⟨1,one_pos,by simpa using hZC⟩) hGr hrat hGbound rfl hZne
    (fun P hP R hR he => hGsep P (Finset.mem_union_right _ hP)
      R (Finset.mem_union_right _ hR) (hzs P hP) (hzs R hR) he)
  have hZG : support G ∪ support Z ⊆ D := by
    have hZsub : support Z ⊆ D := by
      intro x hx
      apply hD
      apply hMI
      rwa [hZsup,Scheme.IdealSheafData.support_comap] at hx
    intro x hx
    obtain hx | hx := hx
    · obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp hx
      have hp : P ∈ E := Classical.byContradiction (fun hn =>
        Finsupp.mem_support_iff.mp hP (hGzero P hn))
      obtain hP' | hP' := Finset.mem_union.mp hp
      · apply closure_minimal _ D.isClosed hxP
        rw [Set.singleton_subset_iff]
        exact hbad P.val (fun hIso => primeAtIso w P hIso
          ((hFs P).mp (Finsupp.mem_support_iff.mp hP')))
      · exact hZsub (Set.mem_iUnion₂.mpr ⟨P,hP',hxP⟩)
    · exact hZsub hx
  have hEx (P : Prime W) (hP : Exceptional w P) : P.locus ⊆ D := by
    apply closure_minimal _ D.isClosed
    rw [Set.singleton_subset_iff]
    exact hbad P.val (fun hIso => primeAtIso w P hIso hP)
  refine ⟨⟨W,w,b.f ≫ R.b,b,⟨hf,rfl⟩,hreg,Z,hZ,A,hA,G,⟨hGe,Session5.qcOfRat ?_ hGr,hGA⟩,
    Q,c,⟨hc0,hQ⟩,?_,⟨D,fun x hx => hD (hM hx),hZG,hEx,hstrict⟩⟩⟩
  · intro P hp
    refine ⟨1,one_pos,?_⟩
    simpa using Graphs.Regular.integralCartier (X := W) hreg P hp
  · intro P t ht
    rw [← discrepancyUnique hk.1 hw (hlog P) ht]
    exact hm P

-- @supports bpf:fibrePlace bpf:replace
-- @proof bpf:uniqueMinimum | 10052 | hard
/-- Principalizing the fibre and perturbing the exceptional coefficients
independently gives a unique positive discrepancy minimum. -/
theorem uniqueMinimum [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (R : Quotient π L)
    (hy : 2 ≤ topologicalKrullDim R.Y.S) : Nonempty (FibreResolution K Δ R) := by
  exact uniqueMinimumProof hp h R hy

end BCHM.BPF
end
