module

public import BCHM.Types.Graphs
public import BCHM.ExceptionalSteps
public import BCHM.Session4.NonLocus
public import BCHM.Session4.LiftLength
public import BCHM.Session4.ExRationalLC
public import BCHM.Session3.AmpleModels
public import BCHM.Session3.GStepsSupport
import BCHM.Session2.AdjunctionRelation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Local reductions for inversion along a unit prime. Components away
from the prime may be discarded, and the discrepancy test on a nef dlt
model extends downstairs outside the proper image of the error support. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Inversion
open Session1 Session4 ExceptionalSteps
variable {k : Type u} [Field k] {X Y W T : Variety k} {K B C : Divisor X}
    {p : ℕ} {S : Prime X} {N : PrimeNormalization S}

theorem subtract_proper {f : Y.S ⟶ X.S} {D E : Divisor X} {G H : Divisor Y}
    (hd : ProperRestriction f D G) (he : ProperRestriction f E H) :
    ProperRestriction f (D-E) (G-H) := by
  obtain ⟨m,c,A,ha,rfl,h⟩ := hd
  obtain ⟨n,b,B,hb,rfl,g⟩ := he
  refine ⟨m+n,Fin.append c (fun i => -b i),Fin.append A B,?_,?_,fun Q => ?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [ha,hb]
  · simp [Fin.sum_univ_add,sub_eq_add_neg]
  obtain ⟨a,s,hs,hG⟩ := h Q
  obtain ⟨a',s',hs',hH⟩ := g Q
  refine ⟨Fin.append a a',Fin.append s s',?_,?_⟩
  · intro i
    cases i using Fin.addCases
    · simpa using hs _
    · simpa using hs' _
  · rw [Finsupp.sub_apply,hG,hH]
    simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,
      neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem proper_unique {f : Y.S ⟶ X.S} {D : Divisor X} {G H : Divisor Y}
    (hx : IsNormal X.S) (hd : ProperRestriction f D G) (he : ProperRestriction f D H) :
    G = H := by
  have h := subtract_proper hd he
  rw [sub_self] at h
  obtain ⟨r,c,A,_,ha,h⟩ := h
  apply sub_eq_zero.mp
  ext Q
  obtain ⟨a,b,hab,heq⟩ := h Q
  exact heq.trans (Adjunction.properZero hx _ _ ha Q a b hab)

private theorem proper_away (D : Divisor X) (hq : QCartier D)
    (h : S.locus ⊆ (support D)ᶜ) :
    ProperRestriction N.ν D 0 := by
  obtain ⟨m,hm,hD⟩ := hq
  let V : X.S.Opens := ⟨(support D)ᶜ,(support_closed D).isOpen_compl⟩
  have hv (Q : Prime N.T) : N.ν Q.val ∈ V := h (by rw [← N.image]; exact ⟨_,rfl⟩)
  have he : EquationOn (m • D) V 1 := by
    refine ⟨one_ne_zero,fun P hP => ?_⟩
    have hzero : D P = 0 := by_contra fun hne => hP (support_of_coeff hne)
    simp [hzero,ord]
  refine ⟨1,fun _ => (m:ℝ)⁻¹,fun _ => m • D,fun _ => hD,?_,fun Q =>
    ⟨fun _ => 1,fun _ => 1,fun _ => ⟨⟨V,hv Q,he⟩,⟨1,map_one _,map_one _⟩,one_ne_zero⟩,
      by simp [ord]⟩⟩
  rw [Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ]
  exact (inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne' : (m:ℝ) ≠ 0) D).symm

private theorem local_discrepancy {g : Modification T X} {E : Prime T} {d : ℝ}
    (h : LogDiscrepancy g K C E d) (hx : g.f E.val ∉ support (B-C)) :
    LogDiscrepancy g K B E d := by
  obtain ⟨L,hl,hk,U,r,c,t,hU,ht,he,h⟩ := h
  let V : X.S.Opens := ⟨(support (B-C))ᶜ,(support_closed _).isOpen_compl⟩
  refine ⟨L,hl,hk,U ⊓ V,r,c,t,⟨hU,hx⟩,ht,fun P hp => ?_,h⟩
  have hz : (B-C) P = 0 := by_contra fun hne => hp.2 (support_of_coeff hne)
  rw [← he P hp.1,Finsupp.add_apply,Finsupp.add_apply,show B P = C P from sub_eq_zero.mp hz]

private theorem extend_along (hx : QFactorial X) (h : Along K C S.locus false)
    (hz : S.locus ⊆ (support (B-C))ᶜ) : Along K B S.locus false := by
  obtain ⟨⟨hn,hK,-⟩,U,hU,h⟩ := h
  let V : X.S.Opens := ⟨(support (B-C))ᶜ,(support_closed _).isOpen_compl⟩
  refine ⟨⟨hn,hK,realCartierOfFactorial hx _⟩,U ⊓ V,fun x hm => ⟨hU hm,hz hm⟩,?_⟩
  intro T ht g E hg
  obtain ⟨d,hd,hp,hs⟩ := h T ht g E hg.1
  exact ⟨d,local_discrepancy hd hg.2,hp,hs⟩

/-- The argument with the nef model only needs to handle boundaries. -/
theorem of_boundary [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hd : InRange p X)
    (hx : QFactorial X) (h : Plt K S.divisor) (he : 0 ≤ B) (hr : RationalDiv B)
    (hs : B S = 0) {L Θ : Divisor N.T} (ha : IsDifferent N K B L Θ) (hk : KltPair L Θ)
    (step : ∀ C : Divisor X, RationalDiv C → C S = 0 → IsBoundary (S.divisor+C) →
      IsDifferent N K C L Θ → Along K (S.divisor+C) S.locus false) :
    Along K (S.divisor+B) S.locus false := by
  let meets := fun P : Prime X => (S.locus ∩ P.locus).Nonempty
  let C := B.filter meets
  have hc (P : Prime X) : C P = if meets P then B P else 0 := Finsupp.filter_apply _ _ _
  have hz : S.locus ⊆ (support (B-C))ᶜ := by
    intro x hx hmem
    obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp hmem
    exact Finsupp.mem_support_iff.mp hP (by simp [hc,show meets P from ⟨x,hx,hxP⟩])
  have hC : RationalDiv C := by
    intro P
    by_cases hm : meets P
    · rw [hc,ite_eq_left hm]; exact hr P
    · exact ⟨0,by simp [hc,hm]⟩
  have hq : QCartier (B-C) := by
    apply rationalCartierOfReal (realCartierOfFactorial hx _)
    intro P
    obtain ⟨q,hq⟩ := hr P
    obtain ⟨r,hr⟩ := hC P
    exact ⟨q-r,by simp [hq,hr]⟩
  have hs' : C S = 0 := by simp [hc,hs]
  have hb : IsBoundary (S.divisor+C) := by
    constructor
    · intro P
      by_cases e : S = P
      · subst P; simp [Prime.divisor,hs']
      by_cases hm : meets P
      · simpa [Prime.divisor,e,hc,hm] using he P
      simp [Prime.divisor,e,hc,hm]
    · intro P
      by_cases e : S = P
      · subst P; simp [Prime.divisor,hs']
      by_cases hm : meets P
      · simpa [Prime.divisor,e,hc,hm] using
          (meetingCoefficient hp hd K B h hx he hs N L Θ ha hk P hm).le
      simp [Prime.divisor,e,hc,hm]
  obtain ⟨_,K',hl,hres,hpr⟩ := ha
  have h' := subtract_proper hpr (proper_away (N := N) _ hq hz)
  rw [show K'+S.divisor+B-(B-C) = K'+S.divisor+C by abel,sub_zero] at h'
  exact extend_along hx (step C hC hs' hb ⟨hs',K',hl,hres,h'⟩) (by simpa using hz)

variable [IsAlgClosed k] {a : Modification Y X}

private theorem along_outside (h : SubPair K B) (R : FullFloor a K B)
    (hz : S.locus ⊆ (a.f '' support (-R.error))ᶜ) :
    Along K B S.locus false := by
  have hy := R.dlt.1.2.1.1
  have : IsProper a.f := isProper_of_isProjectiveMorphism _ a.projective.1
  let U : X.S.Opens := ⟨(a.f '' support (-R.error))ᶜ,
    (a.f.isClosedMap _ (support_closed _)).isOpen_compl⟩
  refine ⟨h,U,hz,?_⟩
  intro T ht g E hE
  obtain ⟨V,r,s,hv,he⟩ := commonModel h.1 a g
  obtain ⟨Q,hQ,_⟩ := s.primeOver ht E
  have hq : a.f (r.f Q.val) = g.f E.val := by
    rw [← Scheme.Hom.comp_apply,he,Scheme.Hom.comp_apply,hQ]
  have hnot : r.f Q.val ∉ support (-R.error) := fun hm => hE ⟨_,hm,hq⟩
  have hp : PullsTo a (K+B) (R.L+(R.G+ -R.error)) := by
    rw [← add_assoc,← sub_eq_add_neg,FullFloor.error,sub_sub_cancel]
    exact R.pull
  have hpair : SubPair R.L (R.G+ -R.error) :=
    ⟨hy,R.dlt.1.2.1.2.1,pullRCartier a h.1 hy h.2.2 hp⟩
  obtain ⟨M,⟨hm,hM⟩,-⟩ := canonicalLift g h.1 ht K h.2.1
  obtain ⟨c,hc,-⟩ := pullbackCoeffUnique h.1 ht g E (K+B) h.2.2
  let d := 1+M E-c
  have hd : LogDiscrepancy g K B E d := ⟨M,hm,hM,by simpa [d] using hc⟩
  have hd' := discrepancyOver h (v := ⟨T,ht,g,E⟩) hd s hv Q hQ
  have hh := (crepantDiscrepancy a r (composeModification s g) he hv K B _ _
    h hpair R.canonical hp Q d).mpr hd'
  have hh' : LogDiscrepancy r R.L R.G Q d :=
    local_discrepancy hh (by
      rw [show R.G-(R.G+ -R.error) = R.error by abel]
      simpa only [support,Finsupp.support_neg] using hnot)
  obtain ⟨δ,hδ,hδ'⟩ := R.dlt.1.2.2 V hv r Q
  exact ⟨d,hd,by rwa [discrepancyUnique R.dlt.1.2.1 hv hh' hδ],by simp⟩

theorem along_of_separated (h : SubPair K B) (R : FullFloor a K B)
    (hne : Nef a.f (R.L+R.G)) {E : Prime Y} (he : a.f E.val = S.val)
    (hsep : ∀ Q, Exceptional a Q → Disjoint E.locus Q.locus)
    (sat : ∀ D : Divisor Y, 0 ≤ D → Nef a.f (-D) → ∀ x : X.S, IsClosed ({x} : Set X.S) →
      x ∈ a.f '' support D → a.f ⁻¹' {x} ⊆ support D) :
    Along K B S.locus false := by
  have hY := R.dlt.1.2.1.1
  have hD := pullRCartier a h.1 hY h.2.2 R.pull
  have hr : RCartier R.error := realSub hne.1 hD
  have hnef : Nef a.f R.error := (nefCurveCriterion _ a.projective hY _ hr).mpr (by
    intro C hc
    have hC := (nefCurveCriterion _ a.projective hY _ hne.1).mp hne C hc
    simpa only [FullFloor.error,degreeSub hY C hne.1 hD,
      degreePullConstant a h.1 hY C hc h.2.2 R.pull,sub_zero] using hC)
  have hpos : 0 ≤ -R.error := neg_nonneg.mpr (nefSign h R hne)
  have : IsProper a.f := isProper_of_isProjectiveMorphism _ a.projective.1
  have ht : LocallyOfFiniteType X.toSpec := by
    obtain ⟨n,i,hi,_,hi'⟩ := X.quasiProjective
    have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
    rw [← hi']; infer_instance
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  have hcl : IsClosed (a.f '' support (-R.error)) := a.f.isClosedMap _ (support_closed _)
  have him : S.locus ⊆ a.f '' E.locus := closure_minimal
    (Set.singleton_subset_iff.mpr ⟨E.val,subset_closure rfl,he⟩)
    (a.f.isClosedMap _ isClosed_closure)
  apply along_outside h R
  intro y hy hy'
  obtain ⟨x,⟨hx,hx'⟩,hc⟩ := nonempty_inter_closedPoints
    (show (S.locus ∩ a.f '' support (-R.error)).Nonempty from ⟨y,hy,hy'⟩)
    (IsClosed.inter isClosed_closure hcl).isLocallyClosed
  obtain ⟨z,hz,hzx⟩ := him hx
  have hmem := sat _ hpos (by rwa [neg_neg]) x hc hx' (show z ∈ a.f ⁻¹' {x} from hzx)
  obtain ⟨Q,hQ,hz'⟩ := Set.mem_iUnion₂.mp hmem
  have hQ' := (fullCoefficients h R).1 Q (by simpa only [Finsupp.support_neg] using hQ)
  exact Set.disjoint_left.mp (hsep Q hQ') hz hz'

end BCHM.Graphs.Inversion
end
