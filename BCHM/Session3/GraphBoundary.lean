module

public import BCHM.Session3.GraphAdjoint
public import BCHM.Session3.CoordinateResolution
import BCHM.Session3.ValRegular
import BCHM.Session3.GStepsSupport
import BCHM.Session2.ResolutionStalk
import BCHM.Session2.ResolutionProduct

/-! The full exceptional boundary on a simultaneous resolution.
The error of the rational principal adjoint is strictly positive
on every prime exceptional over the original base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison
variable {k : Type u} [Field k] {X W : Variety k}
  {a : Modification X W} {K B : Divisor X} {S : Prime X}
  {D : Prime W} {F : Finset X.F} {R : CoordinateGraph a D F}
  {A : Finset (Divisor X)} {I : Finset R.Z.S.IdealSheafData}

theorem CoordinateGraph.effective (R : CoordinateGraph a D F) : 0 ≤ R.H := by
  have h : IsSection R.H ⊤ 1 1 := by simpa using R.sections _ R.one
  intro P
  simpa [ord,Scheme.ord_one] using (unroundedSectionTest _ _ _ _ one_ne_zero).mp h P trivial

theorem CoordinateResolution.exceptional (T : CoordinateResolution R A I) (P : Prime T.M) :
    Exceptional T.c P ↔ Exceptional (Resolution.compose a T.c) P :=
  (T.enum.2 P).symm.trans (T.enumW.2 P)

theorem CoordinateResolution.full_boundary [IsAlgClosed k] (T : CoordinateResolution R A I)
    (hf : QFactorial X) (h : LC K B) (hb : RationalDiv B) (hm : B ∈ A) :
    ∃ L G : Divisor T.M, Dlt L G ∧ RationalDiv G ∧ PushesTo T.c L K ∧
      PushesTo T.c G B ∧ (∀ P, Exceptional T.c P → G P = 1) ∧ ∀ x, SNCAt G x := by
  have hx := h.2.1.1
  have hn := T.reg.normal
  obtain ⟨L,⟨hL,hL'⟩,_⟩ := canonicalLift T.c hx hn K h.2.1.2.1
  obtain ⟨C,_,_,hc⟩ := pullbackExists hx hn T.c B (realCartierOfFactorial hf B)
  let G := C.filter (fun P => ¬Exceptional T.c P) + ∑ Q ∈ T.J.support, Q.divisor
  have he (P : Prime T.M) : G P = if Exceptional T.c P then 1 else C P := by
    have hi : P ∈ T.J.support ↔ Exceptional T.c P := Finsupp.mem_support_iff.trans (T.full P)
    simp only [G,Finsupp.add_apply,Finsupp.filter_apply,Finsupp.finsetSum_apply]
    by_cases hp : Exceptional T.c P
    · rw [Finset.sum_eq_single_of_mem P (hi.mpr hp)]
      · simp [Prime.divisor,hp]
      · intro Q _ hq
        simp [Prime.divisor,hq]
    · rw [Finset.sum_eq_zero]
      · simp [hp]
      · intro Q hQ
        have hne : Q ≠ P := fun h' => hp (hi.mp (h' ▸ hQ))
        simp [Prime.divisor,hne]
  have hfull (P) (hp : Exceptional T.c P) : G P = 1 := (he P).trans (if_pos hp)
  have hpush : PushesTo T.c G B := by
    intro Q P hp
    have hn : ¬Exceptional T.c P := fun h => h (by rw [hp]; exact Q.property)
    rw [he,if_neg hn,hc Q P hp]
  have coeff (P : Prime T.M) : 0 ≤ G P ∧ G P ≤ 1 ∧ ∃ r : ℚ, G P = r := by
    by_cases hp : Exceptional T.c P
    · rw [hfull P hp]
      exact ⟨zero_le_one,le_rfl,1,by simp⟩
    have hq : Order.coheight (T.c.f P.val) = 1 := by simpa [Exceptional] using hp
    let Q : Prime X := ⟨_,hq⟩
    rw [hpush Q P rfl]
    exact ⟨h.1 Q,h.2.bound Q,hb Q⟩
  have hs : ∀ x, SNCAt G x := by
    apply T.snc
    intro P hp
    by_cases hex : Exceptional T.c P
    · exact .inl hex
    have hq : Order.coheight (T.c.f P.val) = 1 := by simpa [Exceptional] using hex
    let Q : Prime X := ⟨_,hq⟩
    rw [hpush Q P rfl] at hp
    exact .inr ⟨B,hm,support_of_coeff hp⟩
  have hsub : SubPair L G := ⟨hn,hL,T.reg.realCartier _⟩
  have hlc : LC L G := ⟨fun P => (coeff P).1,(sncSubLC L G hsub hs).mpr fun P => (coeff P).2.1⟩
  exact ⟨L,G,⟨hlc,⊤,fun x _ => hs x,by intros; trivial⟩,fun P => (coeff P).2.2,
    hL',hpush,hfull,hs⟩

theorem CoordinateResolution.adjoint [IsAlgClosed k] (T : CoordinateResolution R A I)
    (hf : QFactorial X) (h : LC K B) (hb : RationalDiv B) (hm : B ∈ A)
    {L Θ : Divisor W} (hp : Plt L Θ) (hk : PushesTo a K L) (ht : PushesTo a B Θ)
    (he : QPrincipal (L+Θ)) :
    ∃ K' B' E : Divisor T.M, Dlt K' B' ∧ RationalDiv B' ∧
      PushesTo T.c K' K ∧ PushesTo T.c B' B ∧
      GraphAdjoint (Resolution.compose a T.c) K' B' E ∧ ∀ x, SNCAt B' x := by
  obtain ⟨K',B',hd,hr,hk',hb',hfull,hs⟩ := T.full_boundary hf h hb hm
  have hcomp {M : Divisor T.M} {N : Divisor X} {P : Divisor W} (h₁ : PushesTo T.c M N)
      (h₂ : PushesTo a N P) : PushesTo (Resolution.compose a T.c) M P := by
    intro Q J hJ
    have hq := Resolution.coheight_one a hp.1.2.1.1 (T.c.f J.val)
      (by change a.f (T.c.f J.val) = Q.val at hJ; rw [hJ]; exact Q.property)
    exact (h₁ ⟨_,hq⟩ J rfl).trans (h₂ Q _ hJ)
  obtain ⟨E,hE⟩ := graph_adjoint _ T.reg.normal hp he hd.1.2.1.2.1
    (hcomp hk' hk) (hcomp hb' ht) (fun Q hQ => hfull Q ((T.exceptional Q).mpr hQ))
  exact ⟨K',B',E,hd,hr,hk',hb',hE,hs⟩

theorem CoordinateResolution.polarization [IsAlgClosed k] (T : CoordinateResolution R A I)
    (ha : NegativeFloor a K S B) (hD : a.f S.val = D.val)
    {K' B' E : Divisor T.M} (he : GraphAdjoint (Resolution.compose a T.c) K' B' E)
    {G : Divisor X} (hG : PushesTo T.c B' G) (hs' : G S = 1) :
    ∃ (H : Divisor T.M) (m : ℝ), Cartier H ∧ PullsTo T.d R.H H ∧
      0 < m ∧ PushesTo T.c H (m • S.divisor) ∧ 0 ≤ H ∧ ∀ P, H P ≠ 0 → B' P = 1 := by
  obtain ⟨_,hplt,_,_,_,hs,hc,_⟩ := ha
  obtain ⟨H,hH,hcart⟩ := R.ample.1.pull R.normal T.d
  obtain ⟨m,hm,hp⟩ := R.push_polarization hplt.1.2.1.1 hc.2.1 hs hD T.c T.d T.comm
    (hH.pushesTo R.normal T.reg.normal)
  refine ⟨H,m,hcart,hH,hm,hp,effectivePullback T.d R.normal T.reg.normal _ _
    (Session1.realCartier R.ample.1) R.effective hH,fun P hP => ?_⟩
  by_cases hex : Exceptional T.c P
  · exact he.reduced P ((T.exceptional P).mp hex)
  have hq : Order.coheight (T.c.f P.val) = 1 := by simpa [Exceptional] using hex
  let Q : Prime X := ⟨_,hq⟩
  have eq : S = Q := by
    by_contra hn
    exact hP ((hp Q P rfl).trans (by simp [Prime.divisor,hn]))
  rw [hG Q P rfl,← eq,hs']

end BCHM.Graphs
end
