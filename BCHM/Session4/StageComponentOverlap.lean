module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.StageOneComponent
public import BCHM.Session4.FaceInputs
public import BCHM.Session4.FaceStein
import BCHM.Session4.FaceFactor
import BCHM.Session4.StageLineCompare
import BCHM.Session4.DirCuts
import BCHM.Session4.ConnectedFinite
import BCHM.Session4.ExPullback
import BCHM.Session4.AdjointPush
import BCHM.Session4.LocalSemi
import BCHM.Session5.MovBases
import BCHM.Session5.Ample
import Mathlib.Tactic.Module

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Y : Variety k}
    {π : X.S ⟶ U.S} {K Δ L : Divisor X} {p d : ℕ} [InductionBound.{u} p] [CharP k p]

/-- Keep just the selected floor components while retaining the positive
margin. The small rational perturbation preserves rationality. -/
theorem selectUnitComponents (hπ : ProjectiveOver π) (hx : QFactorial X)
    (h : Dlt K Δ) (hq : RationalDiv Δ) (ha : Ample π (L-(K+Δ)))
    (P : Prime X) (hp : Δ P = 1) (E : Finset (Prime X)) (hne : P ∉ E)
    (he : ∀ Q ∈ E, Δ Q = 1) :
    ∃ B : Divisor X, Dlt K B ∧ RationalDiv B ∧ Ample π (L-(K+B)) ∧ B P = 1 ∧
      FloorLocus (B-P.divisor) = ⋃ Q ∈ E, Q.locus := by
  let H := Δ.filter (fun Q => Q ≠ P ∧ Q ∉ E)
  have hH (Q) : H Q = if Q ≠ P ∧ Q ∉ E then Δ Q else 0 := Finsupp.filter_apply ..
  have h0 : 0 ≤ H := fun Q => by
    rw [Finsupp.zero_apply,hH]
    split
    · exact h.1.1 Q
    exact le_rfl
  have hle : H ≤ Δ := fun Q => by
    rw [hH]
    split
    · exact le_rfl
    exact h.1.1 Q
  obtain ⟨ε,hε,hopen⟩ := ampleOpen π hπ h.1.2.1.1 _ H ha (realCartierOfFactorial hx H)
  obtain ⟨q,hq0,hqε⟩ := exists_rat_btwn (lt_min hε one_pos)
  have ht := hqε.trans_le (min_le_right _ _)
  let B := Δ-(q:ℝ) • H
  have hB : 0 ≤ B := sub_nonneg.mpr
    ((smul_le_smul_of_nonneg_right ht.le h0).trans (by rwa [one_smul]))
  have hD := Directed.dlt_lower h (realCartierOfFactorial hx (K+B)) hB
    (sub_le_self _ (smul_nonneg hq0.le h0))
  have hP : B P = 1 := by simp [B,Finsupp.sub_apply,Finsupp.smul_apply,hH,hp]
  refine ⟨B,hD,?_,?_,hP,?_⟩
  · intro Q
    obtain ⟨b,hb⟩ := hq Q
    by_cases hQ : Q ≠ P ∧ Q ∉ E
    · exact ⟨b-q*b,by simp [B,Finsupp.sub_apply,Finsupp.smul_apply,hH,hQ,hb]⟩
    exact ⟨b,by simp [B,Finsupp.sub_apply,Finsupp.smul_apply,hH,hQ,hb]⟩
  · rw [show L-(K+B) = L-(K+Δ)+(q:ℝ) • H by dsimp [B]; abel]
    exact hopen _ (by rw [abs_of_pos hq0]; exact hqε.trans_le (min_le_left _ _))
  · have hunit (Q : Prime X) : (B-P.divisor) Q = 1 ↔ Q ∈ E := by
      by_cases hQP : Q = P
      · simp [hQP,Prime.divisor,hP,hne]
      rw [Finsupp.sub_apply,show P.divisor Q = 0 by simp [Prime.divisor,Ne.symm hQP],sub_zero]
      by_cases hQ : Q ∈ E
      · simp [B,hH,hQ,he Q hQ]
      rw [iff_false_intro hQ]
      have hval : B Q = (1-(q:ℝ)) * Δ Q := by
        simp [B,hH,hQP,hQ,sub_mul]
      apply iff_false_intro
      exact ne_of_lt (hval.le.trans_lt ((mul_le_of_le_one_right (sub_nonneg.mpr ht.le)
        (h.1.2.bound Q)).trans_lt (sub_lt_self _ hq0)))
    simp only [FloorLocus,hunit]

theorem rationalDifferent {B : Divisor X} {G : Divisor Y} (hB : RationalDiv B)
    (hr : ∀ Q, G Q ∈ Strata.differences (insert 0 (Set.range B))) : RationalDiv G := by
  intro Q
  rcases hr Q with h|⟨m,n,b,_,hb,_,he⟩
  · exact ⟨1,by simpa using h⟩
  have hq (i) : ∃ q : ℚ, b i = (q : ℝ) := by
    rcases hb i with h|⟨P,hP⟩
    · exact ⟨0,by simpa using h⟩
    rw [← hP]
    exact hB P
  choose c hc using hq
  exact ⟨1-(1-∑ i,c i)/m,by rw [he]; push_cast; simp only [hc]⟩

theorem semiampleRestrictionOfSemiOn {E : Set X.S} (hx : IsNormal X.S)
    (h : SemiOn π L E) (i : Y.S ⟶ X.S) (hi : Set.range i ⊆ E)
    {m : ℕ} {M : Divisor Y} (hr : RestrictsCartier i (m • L) M) :
    SemiampleQ (i ≫ π) M := by
  obtain ⟨r,A,T,j,hr',hA,hj,_,hE,n,hn,hgen⟩ := h
  obtain ⟨a,ha⟩ := liftReduced j i (hi.trans hE.ge)
  obtain ⟨D,hD⟩ := lineOfCartier hx hr.1
  apply semiampleOfLine hr.2.1 (hD.restrict hx hr)
  refine ⟨r*n,Nat.mul_pos hr' hn,fun V => ?_⟩
  have hg := (hgen V).pullOpen a
  rw [← Scheme.Hom.comp_preimage,← Category.assoc,ha] at hg
  have hg' := generatesAcrossPresentations hx hA hD hg
  simpa only [Category.id_comp,generatesPull] using hg'

private theorem antiAmpleOnStein {K B M : Divisor X} {g : X.S ⟶ Y.S}
    (hπ : ProjectiveOver π) (h : Dlt K B) (hm : QCartier M)
    (ha : Ample π (M-(K+B))) (hs : Stein π M g) : Ample g (-(K+B)) := by
  obtain ⟨hc,q,H,hq,he,hH,_,hpull⟩ := hs
  have hx := h.1.2.1.1
  have ha' := Face.ampleFactor hx hπ hc.1 he ha
  have hM := realOfQ hm
  have hD := h.1.2.1.2.2
  have hN : RCartier (-(K+B)) := by simpa only [neg_one_smul] using realSmul hD (-1)
  apply (ampleConeCriterion g hc.1 hx _ hN).mpr
  intro α hα hn
  have hdeg (C : Curve X) (hC : C.Vertical g) : degree C (-(K+B)) = degree C (M-(K+B)) := by
    rw [degreeNeg hx C hD,degreeSub hx C hM hD,degreeQPull hx hc.2.1 hm hpull C hC,zero_sub]
  rw [cone_eq hN (ampleReal ha') hdeg hα]
  exact (ampleConeCriterion g hc.1 hx _ (ampleReal ha')).mp ha' α hα hn

set_option maxHeartbeats 1800000 in
/-- The normalized component has a semiample restriction. The inverse
image of the selected overlap has connected geometric fibres over the
corresponding Stein base. Both lower inputs are used in smaller dimension. -/
theorem steinOverlap (hp : p.Prime) (I : Face.Inputs p k d)
    (hin : InScope p X) (hle : topologicalKrullDim X.S ≤ d)
    (hfac : QFactorial X) (hπ : ProjectiveOver π)
    (h : Dlt K Δ) (hq : RationalDiv Δ) (hn : Nef π L) (hc : QCartier L)
    (ha : Ample π (L-(K+Δ))) (P : Prime X) (hp' : Δ P = 1)
    (E : Finset (Prime X)) (hne : P ∉ E) (he : ∀ Q ∈ E, Δ Q = 1) :
    ∃ (N : PrimeNormalization P) (m : ℕ) (M : Divisor N.T) (Y : Variety k)
      (g : N.T.S ⟶ Y.S), ProjectiveOver N.ν ∧ Set.range N.ν = P.locus ∧
      UniversallyInjective N.n.f ∧ 0 < m ∧ RestrictsCartier N.ν (m • L) M ∧
      Stein (N.ν ≫ π) M g ∧ ConnectedOver g (N.ν ⁻¹' ⋃ Q ∈ E, Q.locus) := by
  have hx := h.1.2.1.1
  obtain ⟨B,hB,hBq,hamp,hBP,hF⟩ := selectUnitComponents hπ hfac h hq ha P hp' E hne he
  obtain ⟨N,hν,him,hdim⟩ := normalizeComponent P
  have hsmall : topologicalKrullDim N.T.S < topologicalKrullDim X.S := by
    obtain ⟨d,he⟩ := dimensionNatural N.T
    rw [hdim,he]
    exact_mod_cast Nat.lt_succ_self d
  have hproj : ProjectiveOver (N.ν ≫ π) :=
    ⟨IsProjectiveMorphism.comp hν.1 hπ.1,by rw [Category.assoc,hπ.2,hν.2]⟩
  have hD : P.divisor + (B-P.divisor) = B := by abel
  have hP0 : (B-P.divisor) P = 0 := by simp [Finsupp.sub_apply,Prime.divisor,hBP]
  obtain ⟨hun,hsur⟩ := unitNormalization hp hin.inRange K _ (hD.symm ▸ hB) hP0
    (hfac _ (Comparison.primeIntegral P)) N
  let R : Strata.Normalization P.locus := ⟨N.S,N.T,N.normal,N.i,N.closed,N.image,N.overK,
    N.n,N.finite⟩
  obtain ⟨J,G,hG,hres,hGr,_,hGF,hcoeff⟩ := Directed.prime_adjoint hp hin hfac hB hBP R
  have hr : RationalDiv G := rationalDifferent hBq hcoeff
  have hf : QCartier (Floor G) := by
    have heq : Floor G = G-Fraction G := by
      ext Q
      by_cases hQ : G Q = 1 <;> simp [Floor,Fraction,hQ]
    exact heq.symm ▸ hGr
  have hsemi := oneComponentFromLowerDimension hp
    (fun hT hR hπ' hM => I.free hR (hT.trans_le hle) _ hπ' _ _ _ hM) hin hfac hπ h hn hc ha P hp'
  obtain ⟨m,hm,hmL⟩ := hc
  obtain ⟨M,hM⟩ := restrictCartier_exists hx N.ν hmL
  have hsq := semiampleRestrictionOfSemiOn hx hsemi N.ν him.le hM
  have hmq : QCartier M := ⟨1,one_pos,by simpa using hM.2.1⟩
  obtain ⟨Y,g,hst⟩ := Face.steinOfSemi N.normal hproj hmq hsq
  have hscale : Nef π (((m:ℝ)-1) • L) := by
    apply (nefCurveCriterion π hπ hx _ (realSmul hn.1 _)).mpr
    intro C hC
    rw [degree_smul hx C hn.1]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hm))
      ((nefCurveCriterion π hπ hx L hn.1).mp hn C hC)
  have ha' : Ample π (m • L-(K+B)) := by
    have he : m • L-(K+B) = (L-(K+B)) + ((m:ℝ)-1) • L := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      module
    rw [he]
    exact ampleAddNef π hπ hx _ _ hamp hscale
  have hRes : Restricts N.ν (m • L-(K+B)) (M-(J+G)) := by
    simpa only [neg_one_smul,← sub_eq_add_neg] using
      restrictLinear (restrictAsReal hM) hres (-1)
  let : AlgebraicGeometry.IsFinite N.n.f := N.finite
  let : IsClosedImmersion N.i := N.closed
  let : IsAffineHom N.ν := by unfold PrimeNormalization.ν; infer_instance
  have hAM := restrictMarginAmple hπ hx N.ν hν N.normal ha' hRes
    (realSub (realCartier hM.2.1) hG.1.2.1.2.2)
  have hneg := antiAmpleOnStein hproj hG hmq hAM hst
  have hcon := I.connected ⟨hin.1,hsmall.trans hin.2⟩ (hsmall.trans_le hle) hst.1 hG hr hf hneg
  rw [hGF,hF] at hcon
  exact ⟨N,m,M,Y,g,hν,him,hun,hm,hM,hst,hcon⟩

end BCHM.BPF
end
