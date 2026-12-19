module

public import BCHM.Session4.ExMarkedModification
public import BCHM.Session4.ExPullback
import BCHM.Session4.DirRestart
import BCHM.Session3.GStepsSupport
import BCHM.Session1.EffectiveDegree
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith

/-! Removing a correction supported over fibres on which the initial
divisor is pulled back from the base. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4.FullProgram
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k} {a : Modification Y X}

private theorem degreeAwayPrime (hx : IsNormal X.S) (hf : QFactorial X)
    (C : Curve X) (P : Prime X) (ha : ∀ x, C.f x ∉ P.locus) :
    degree C P.divisor = 0 := by
  have hq : QCartier P.divisor := by
    apply hf
    intro Q
    by_cases he : P = Q
    · exact ⟨1, by simp [Prime.divisor, he]⟩
    · exact ⟨0, by simp [Prime.divisor, he]⟩
  obtain ⟨m,hm,hc⟩ := hq
  have he (x : C.T.S) : LocalEquation (m • P.divisor) (C.f x) 1 := by
    refine ⟨⟨P.locusᶜ,isClosed_closure.isOpen_compl⟩,ha x,one_ne_zero,fun Q hQ => ?_⟩
    have hn : Q ≠ P := by
      rintro rfl
      exact hQ (subset_closure (Set.mem_singleton _))
    simp [Prime.divisor, Finsupp.single_eq_of_ne hn, ord, Scheme.ord_one]
  have hzero : Cartier (0 : Divisor C.T) :=
    fun _ => ⟨⊤,1,trivial,one_ne_zero,by simp [ord, Scheme.ord_one]⟩
  have hr : RestrictsCartier C.f (m • P.divisor) 0 := by
    refine ⟨hc,hzero,1,1,he _,one_ne_zero,fun Q =>
      ⟨1,1,he _,?_,one_ne_zero,by simp [ord,Scheme.ord_one]⟩⟩
    exact ⟨1,by simp,by simp⟩
  have hv := degree_cartier hx C hr
  rw [map_zero,← Nat.cast_smul_eq_nsmul ℝ,degree_smul hx C (realCartierOfFactorial hf _)] at hv
  exact (mul_eq_zero.mp hv).resolve_left (by exact_mod_cast hm.ne')

private theorem degreeAway (hx : IsNormal X.S) (hf : QFactorial X)
    (C : Curve X) (D : Divisor X) (ha : ∀ x, C.f x ∉ support D) :
    degree C D = 0 := by
  have he : ∑ P ∈ D.support, D P • P.divisor = D := by
    simpa only [Finsupp.sum,Prime.divisor,Finsupp.smul_single_one] using Finsupp.sum_single D
  rw [← he,degree_sum hx C _ _ (fun _ => realCartierOfFactorial hf _)]
  refine Finset.sum_eq_zero fun P hP => ?_
  rw [degree_smul hx C (realCartierOfFactorial hf _),degreeAwayPrime hx hf C P,mul_zero]
  exact fun x hx => ha x (Set.mem_iUnion₂.mpr ⟨P,hP,hx⟩)

private theorem centreSubset (φ : BirationalContraction a.f) (b : Modification φ.Y X)
    (hb : b.f = φ.ρ) {D : Divisor Y} {D' : Divisor φ.Y} (h : TransformsTo φ D D') :
    b.f '' support D' ⊆ a.f '' support D := by
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨Q,hQ,hx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal Q).exists
  let P : Prime Y := ⟨_,φ.noExtraction E (by rw [hE,Q.property])⟩
  have hP : D P ≠ 0 := by rw [← h E P Q rfl hE]; exact Finsupp.mem_support_iff.mp hQ
  have hv : b.f Q.val ∈ a.f '' support D :=
    ⟨P.val,Graphs.support_of_coeff hP,sameOriginalCentre a φ b hb E P Q rfl hE⟩
  exact ((specializes_iff_mem_closure.mpr hx).map b.f.continuous).mem_closed
    (a.f.isClosedMap _ (Graphs.support_closed D)) hv

/-- An effective correction over a closed set of fibres on which the
initial divisor is pulled back can be dropped after the contraction.
Over its image use pullbacks on both models. Away from that image use
effectivity of the correction. -/
theorem restoreOffSupport (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D N M : Divisor Y} {A : Divisor X} (hf : QFactorial Y)
    (hA : RCartier A) (hM : PullsTo a A M) (hN : 0 ≤ N)
    (hsep : Disjoint (a.f '' support (D-M)) (a.f '' support N))
    (φ : BirationalContraction a.f) (b : Modification φ.Y X) (hb : b.f = φ.ρ)
    (hf' : QFactorial φ.Y) {D' N' : Divisor φ.Y}
    (htD : TransformsTo φ D D') (htN : TransformsTo φ N N')
    (hc : NonPositive φ (D-N) (D'-N')) (hn : Nef φ.ρ (D'-N')) :
    NonPositive φ D D' ∧ Nef φ.ρ D' := by
  obtain ⟨M',hM',hrM',_⟩ := pullbackExists hx φ.normal b A hA
  have htM := transformsOriginalPullback a φ b hb hx hy hA hM hM'
  have htE : TransformsTo φ (D-M) (D'-M') := by
    intro E P Q hP hQ
    rw [Finsupp.sub_apply,Finsupp.sub_apply,htD E P Q hP hQ,htM E P Q hP hQ]
  have hsD := centreSubset φ b hb htE
  have hsN := centreSubset φ b hb htN
  have hr := realCartierOfFactorial hf
  have hr' := realCartierOfFactorial hf'
  refine ⟨⟨hr' _,?_⟩,(nefCurveCriterion _ φ.projective φ.normal _ (hr' _)).mpr ?_⟩
  · obtain ⟨J,hJ,_,hpJ⟩ := pullbackExists hy φ.normalW φ.a D (hr D)
    obtain ⟨J',hJ',_,hpJ'⟩ := pullbackExists φ.normal φ.normalW φ.b D' (hr' D')
    obtain ⟨I,hI,_,_⟩ := pullbackExists hy φ.normalW φ.a N (hr N)
    obtain ⟨I',hI',_,_⟩ := pullbackExists φ.normal φ.normalW φ.b N' (hr' N')
    intro E
    refine ⟨J E,J' E,hJ E,hJ' E,?_,fun hE => ?_⟩
    · by_cases hE : b.f (φ.b.f E.val) ∈ a.f '' support N
      · obtain ⟨U,hU,_,_⟩ := pullbackExists hy φ.normalW φ.a M (hr _)
        obtain ⟨V,hV,_,_⟩ := pullbackExists φ.normal φ.normalW φ.b M' hrM'
        let c := composeModification φ.a a
        let d := composeModification φ.b b
        have hcd : c.f = d.f := by change φ.a.f ≫ a.f = φ.b.f ≫ b.f; rw [hb,φ.overBase]
        have hU' := pullbackComposite a φ.a c rfl hx hy φ.normalW _ _ _ hA hM hU
        have hV' := pullbackComposite b φ.b d rfl hx φ.normal φ.normalW _ _ _ hA hM' hV
        rw [← modificationEqOfMap c d hcd] at hV'
        have e := samePullback c hx φ.normalW hA hU' hV'
        have h₁ : (J-U) E = 0 := by
          by_contra hh
          apply Set.disjoint_left.mp hsep _ hE
          refine ⟨_,Graphs.pull_support_subset hy (pullsSub φ.a hJ hU) (Graphs.support_of_coeff hh),?_⟩
          exact congrArg (fun f : φ.W.S ⟶ X.S => f E.val) hcd
        have h₂ : (J'-V) E = 0 := by
          by_contra hh
          exact Set.disjoint_left.mp hsep (hsD ⟨_,Graphs.pull_support_subset φ.normal
            (pullsSub φ.b hJ' hV) (Graphs.support_of_coeff hh),rfl⟩) hE
        rw [Finsupp.sub_apply,e] at h₁
        rw [Finsupp.sub_apply] at h₂
        exact le_of_eq ((sub_eq_zero.mp h₂).trans (sub_eq_zero.mp h₁).symm)
      have hz : I' E = 0 := by
        by_contra hh
        exact hE (hsN ⟨_,Graphs.pull_support_subset φ.normal hI' (Graphs.support_of_coeff hh),rfl⟩)
      have hpI := effectivePullback φ.a hy φ.normalW _ _ (hr _) hN hI
      obtain ⟨u,v,hu,hv,hle,_⟩ := hc.2 E
      rw [← ((pullsSub φ.a hJ hI) E).unique hu hy,
        ← ((pullsSub φ.b hJ' hI') E).unique hv φ.normal,
        Finsupp.sub_apply,Finsupp.sub_apply,hz,sub_zero] at hle
      exact hle.trans (sub_le_self _ (hpI E))
    · let P : Prime Y := ⟨_,φ.noExtraction E hE⟩
      let Q : Prime φ.Y := ⟨_,hE⟩
      exact (hpJ' Q E rfl).trans ((htD E P Q rfl rfl).trans (hpJ P E rfl).symm)
  · intro C hv
    by_cases hm : C.f (genericPoint C.T.S) ∈ support N'
    · have hdis (x : C.T.S) : C.f x ∉ support (D'-M') := by
        intro hv'
        exact Set.disjoint_left.mp hsep (hsD ⟨_,hv',rfl⟩) (hsN
          ⟨_,hm,by rw [hb]; exact hv _ _⟩)
      have hz := degreeAway φ.normal hf' C _ hdis
      rw [degreeSub φ.normal C (hr' _) hrM',degreePullConstant b hx φ.normal C (hb ▸ hv) hA hM',
        sub_zero] at hz
      exact hz.ge
    have hv' := (nefCurveCriterion _ φ.projective φ.normal _ hn.1).mp hn C hv
    rw [degreeSub φ.normal C (hr' _) (hr' _)] at hv'
    exact (effective_degree φ.normal C (hr' _) (Directed.transform_nonneg φ htN hN) hm).trans
      (sub_nonneg.mp hv')

end BCHM.Session4.FullProgram
end
