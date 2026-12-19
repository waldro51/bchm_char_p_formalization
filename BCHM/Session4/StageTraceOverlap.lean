module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.StageTraceWeight
public import BCHM.Session4.StageTraceAmple
public import BCHM.Session4.StageComponentOverlap
public import BCHM.Session4.StageFaceConnectedSteps
public import BCHM.Session4.FaceAll
import BCHM.Session4.FaceFactor
import BCHM.Session4.DirCuts
import BCHM.Session4.ExPullback
import BCHM.Session5.Vertices
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {π : X.S ⟶ U.S} {K B M C : Divisor X} {p d : ℕ} [InductionBound.{u} p] [CharP k p]

theorem remainderFloor {V : Prime X} (hV : B V = 1)
    (hunit : ∀ Q, Q ≠ V → (B Q = 1 ↔ C Q ≠ 0)) (hC : C V = 0) :
    FloorLocus (B-V.divisor) = support C ∧ FloorLocus B = V.locus ∪ support C := by
  have hiff (Q : Prime X) : (B-V.divisor) Q = 1 ↔ C Q ≠ 0 := by
    by_cases he : Q = V
    · subst Q
      simp [Prime.divisor,hV,hC]
    simpa [Prime.divisor,Finsupp.single_apply,Ne.symm he] using hunit Q he
  constructor
  · ext x
    simp only [FloorLocus,support,Set.mem_iUnion,Finsupp.mem_support_iff,hiff]
  have he (Q : Prime X) : B Q = 1 ↔ Q = V ∨ C Q ≠ 0 := by
    by_cases h : Q = V
    · subst Q; simp [hV]
    exact (hunit Q h).trans (or_iff_right h).symm
  ext x
  simp only [FloorLocus,support,Set.mem_iUnion,he,Finsupp.mem_support_iff,Set.mem_union]
  constructor
  · rintro ⟨Q,h|h,hx⟩
    · rw [h] at hx; exact .inl hx
    exact .inr ⟨Q,h,hx⟩
  · rintro (hx|⟨Q,h,hx⟩)
    · exact ⟨V,.inl rfl,hx⟩
    exact ⟨Q,.inr h,hx⟩

set_option maxHeartbeats 3200000 in
/-- On the normalized new component the adjoint and the remainder form
a zero-face problem strictly below the dimension of the starting pair.
The chosen positive rational scale is absorbed into the Cartier power. -/
theorem traceOverlap (hp : p.Prime) (I : Face.Inputs p k d)
    (hd : InScope p X) (hle : topologicalKrullDim X.S ≤ d) (hπ : ProjectiveOver π)
    (hx : QFactorial X) (h : Dlt K B) (hq : RationalDiv B) (ha : HasAmplePart π B)
    (hm : QCartier M) (hn : Nef π M) (he : 0 ≤ C) (hr : QCartier C)
    (b : ℚ) (hb : 0 < b) (hrel : QRel π (K+B) ((b:ℝ) • M - C))
    (V : Prime X) (hV : B V = 1) (hunit : ∀ Q, Q ≠ V → (B Q = 1 ↔ C Q ≠ 0))
    (hC : C V = 0) (hs : SemiOn π M (support C)) :
    ∃ (N : PrimeNormalization V) (m : ℕ) (D : Divisor N.T) (Y : Variety k)
      (g : N.T.S ⟶ Y.S), ProjectiveOver N.ν ∧ Set.range N.ν = V.locus ∧
      UniversallyInjective N.n.f ∧ 0 < m ∧ RestrictsCartier N.ν (m • M) D ∧
      Stein (N.ν ≫ π) D g ∧ ConnectedOver g (N.ν ⁻¹' support C) := by
  have hnormal := h.1.2.1.1
  obtain ⟨N,hν,him,hdim⟩ := normalizeComponent V
  have hsmall : topologicalKrullDim N.T.S < topologicalKrullDim X.S := by
    obtain ⟨d',h⟩ := dimensionNatural N.T
    rw [hdim,h]
    exact_mod_cast Nat.lt_succ_self d'
  have hin : InScope p N.T := ⟨hd.1,hsmall.trans hd.2⟩
  have hlt := hsmall.trans_le hle
  have hproj : ProjectiveOver (N.ν ≫ π) :=
    ⟨IsProjectiveMorphism.comp hν.1 hπ.1,by rw [Category.assoc,hπ.2,hν.2]⟩
  let H := B-V.divisor
  have hsum : V.divisor+H = B := by unfold H; abel
  have hH : H V = 0 := by simp [H,hV,Prime.divisor]
  have hH0 : 0 ≤ H := by
    intro Q
    by_cases hQ : Q = V
    · subst Q; exact hH.ge
    simpa [H,Prime.divisor,Finsupp.single_apply,Ne.symm hQ] using h.1.1 Q
  have hDlt : Dlt K (V.divisor+H) := hsum.symm ▸ h
  obtain ⟨hun,_⟩ := unitNormalization hp hd.inRange K H hDlt hH (hx _ (Comparison.primeIntegral V)) N
  obtain ⟨J,G,hg,hl⟩ := lcAdjunction hp hd.inRange K H hDlt.1 hH N
  obtain ⟨hG,_,_,hf⟩ := dltAdjunction hp hd.inRange K H hDlt hH hx N J G hg
  have hcoeff := Directed.marked_bound hp hd hx hDlt hH0 hg hl
  have hgrat := rationalDifferent (hsum.symm ▸ hq) (fun Q => (hcoeff Q).1)
  have hgap := traceAmplePart hp hd hx hπ hDlt hH0 (hsum.symm ▸ ha) hν hg hl hf
  let R : Strata.Normalization V.locus :=
    ⟨N.S,N.T,N.normal,N.i,N.closed,N.image,N.overK,N.n,N.finite⟩
  have hfq : QCartier (Floor G) := by
    have he' : Floor G = G-Fraction G := by
      ext Q
      by_cases hQ : G Q = 1 <;> simp [Floor,Fraction,hQ]
    rw [he']
    exact Directed.reduced_floor hp hd hx hDlt hH R G hf (fun Q => (hcoeff Q).2)
  have hres : Restricts N.ν (K+B) (J+G) := by
    rw [← hsum]
    exact Directed.restricts_adj hnormal hg
  have hjg := qPullOfRationalRestriction (ratAdd (ratOfCanonical h.1.2.1.2.1) hq)
    (ratAdd (ratOfCanonical hG.1.2.1.2.1) hgrat) hres
  obtain ⟨F,hF,hF0,hFs⟩ := traceRemainder (N := N) hnormal hr he hC
  obtain ⟨A,m,n,hm',hn',hres',hA,hAn,hAs⟩ :=
    traceWeight hnormal N.normal hπ hν b hb hm hn (isClosedDivisorSupport C) hs
  have hGF : FloorLocus G = N.ν ⁻¹' support C :=
    hf.trans (congrArg (fun E => N.ν ⁻¹' E) (remainderFloor hV hunit hC).1)
  have hface : FaceConditions (N.ν ≫ π) J G A F :=
    ⟨hproj,hG,hgrat,hfq,hA.cartier,hAn,hF.cartier,hF0,hFs.trans hGF.symm,
      qRelRestriction hnormal hrel hjg (hA.difference hF),hGF.symm ▸ hAs⟩
  obtain ⟨Y,g,hst⟩ := Face.steinOfSemi N.normal hproj hA.cartier
    (Face.semiample hp I hin hlt hface hgap)
  have hconn := faceConnectedFromSteps hp I.toStepInputs hin hlt hface hgap g hst
  rw [hGF] at hconn
  exact ⟨N,n,m • A,Y,g,hν,him,hun,hn',hres',hst.multiple hm',hconn⟩

end BCHM.BPF
end
