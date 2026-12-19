module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.FaceStart
public import BCHM.Session4.ExPullback
import BCHM.Session5.Ample
import BCHM.Session5.Vertices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Y : Variety k}
    {π : X.S ⟶ U.S} {f : X.S ⟶ Y.S} {q : Y.S ⟶ U.S}
    {K Δ M C D : Divisor X} {p : ℕ} [CharP k p]

theorem ampleFactor (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (hf : ProjectiveOver f) (he : f ≫ q = π) (ha : Ample π D) : Ample f D := by
  have hmono : Cone f ⊆ Cone π := by
    apply closure_mono
    rintro _ ⟨n,R,t,h,rfl⟩
    refine ⟨n,R,t,fun i => ⟨?_,(h i).2⟩,rfl⟩
    rw [← he]
    exact fun x y => congrArg q ((h i).1 x y)
  apply (ampleConeCriterion f hf hx _ (ampleReal ha)).mpr
  exact fun α hα hne => (ampleConeCriterion π hπ hx _ (ampleReal ha)).mp ha α (hmono hα) hne

/-- Remove the ample summand and a small part of the entire Cartier floor.
An ample real summand is enough for this perturbation. -/
theorem lowerFraction (hp : p.Prime) (hπ : ProjectiveOver π) (h : Dlt K Δ)
    (hf : QCartier (Floor Δ)) (ha : AmpleFraction π Δ) :
    ∃ G, KltPair K G ∧ Ample π (Δ-G) := by
  obtain ⟨A,he,ha,hsmall⟩ := ha
  have hfrac : Fraction Δ = Δ - Floor Δ := by
    ext P
    by_cases h : Δ P = 1 <;> simp [Fraction,Floor,h]
  rw [hfrac] at hsmall
  have hx := h.1.2.1.1
  obtain ⟨ε,hε,hopen⟩ := ampleOpen π hπ hx A (Floor Δ) ha (realOfQ hf)
  obtain ⟨t,ht,hlt⟩ := exists_between (lt_min hε one_pos)
  have ht' := hlt.trans_le (min_le_right _ _)
  let D := A + t • Floor Δ
  have hd : Ample π D := hopen t (by rw [abs_of_pos ht]; exact hlt.trans_le (min_le_left _ _))
  have hn : 0 ≤ Floor Δ := by
    intro P
    change (0:ℝ) ≤ if Δ P = 1 then 1 else 0
    split <;> simp
  have hle : D ≤ Δ := (add_le_add le_rfl
    (smul_le_smul_of_nonneg_right ht'.le hn)).trans (by
      rw [one_smul]
      exact le_sub_iff_add_le.mp hsmall)
  have hpos : 0 ≤ D := add_nonneg he (smul_nonneg ht.le hn)
  have hl : Dlt K (Δ-D) := Directed.dlt_lower h
    (by rw [← add_sub_assoc]; exact realSub h.1.2.1.2.2 (ampleReal hd))
    (sub_nonneg.mpr hle) (sub_le_self _ hpos)
  refine ⟨Δ-D, Directed.klt_empty_floor hp hl ?_, by rwa [sub_sub_cancel]⟩
  intro P heq
  have hP := le_antisymm (h.1.2.bound P) (heq ▸ (sub_le_self Δ hpos) P)
  have h₀ : 0 ≤ A P := he P
  change Δ P - (A P + t * (if Δ P = 1 then 1 else 0)) = 1 at heq
  rw [if_pos hP,hP] at heq
  linarith

theorem lower (hp : p.Prime) (hπ : ProjectiveOver π) (h : Dlt K Δ)
    (hf : QCartier (Floor Δ)) (ha : HasAmplePart π Δ) :
    ∃ G, KltPair K G ∧ Ample π (Δ-G) := by
  obtain ⟨A,hA,ha,he,hsmall⟩ := ha
  apply lowerFraction hp hπ h hf
  have hfrac : Fraction Δ = Δ - Floor Δ := by
    ext P
    by_cases h : Δ P = 1 <;> simp [Fraction,Floor,h]
  exact ⟨A,he,ha,by rwa [hfrac]⟩

variable [InductionBound.{u} p]

/-- With base point freeness in this dimension, take the contraction of
the corrected adjoint, then apply the theorem again over its target. -/
theorem steinWithLower (hp : p.Prime) (hd : InScope p X)
    (bpf : ∀ {V : Variety k} (g : X.S ⟶ V.S), ProjectiveOver g →
      ∀ B L, Margin g K B L → SemiampleQ g L)
    (h : FaceConditions π K Δ M C) (ha : ∃ G, KltPair K G ∧ Ample π (Δ-G))
    (hn : NefOnZero π M (K+Δ)) :
    ∃ (c : ℕ) (Y : Variety k) (f : X.S ⟶ Y.S), Stein π (K+Δ+c • M) f ∧ SemiampleQ f M := by
  obtain ⟨hπ,hpair,hr,hfloor,hm,hnef,_⟩ := h
  have hx := hpair.1.2.1.1
  obtain ⟨c,hc⟩ := nefAdjointOfFace hp hd hπ hpair.1 hm hnef hn
  let P := K+Δ+c • M
  have hP : Nef π P := hc c le_rfl
  have hqc : QCartier P := by
    refine rationalCartierOfReal hP.1 (ratAdd (ratAdd (ratOfCanonical hpair.1.2.1.2.1) hr) ?_)
    intro E
    obtain ⟨r,he⟩ := ratOfQC hm E
    exact ⟨c*r, by simp [he,Finsupp.smul_apply,nsmul_eq_mul]⟩
  obtain ⟨G,hk,hA⟩ := ha
  have hnc : Nef π (c • M) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    apply (nefCurveCriterion π hπ hx _ (realSmul hnef.1 _)).mpr
    intro R hv
    rw [degree_smul hx R hnef.1]
    exact mul_nonneg (Nat.cast_nonneg _) ((nefCurveCriterion π hπ hx _ hnef.1).mp hnef R hv)
  have hpos : Ample π (P-(K+G)) := by
    rw [show P-(K+G) = (Δ-G)+c • M by unfold P; abel]
    exact ampleAddNef _ hπ hx _ _ hA hnc
  have hs := bpf π hπ G P ⟨hk,hqc,hP,1,one_pos,by
    rw [one_smul]; exact ⟨nefOfAmple hpos,_,hpos,le_rfl⟩⟩
  obtain ⟨Y,g,hg⟩ := steinOfSemi hx hπ hqc hs
  refine ⟨c,Y,g,hg,?_⟩
  obtain ⟨hg,q,H,_,he,_,_,hpull⟩ := hg
  have hv (R : Curve X) (hR : R.Vertical g) : R.Vertical π := by
    rw [← he]
    exact fun x y => congrArg q (hR x y)
  have hnf : Nef g M := (nefCurveCriterion g hg.1 hx _ hnef.1).mpr
    fun R hR => (nefCurveCriterion π hπ hx _ hnef.1).mp hnef R (hv R hR)
  have hneg : Nef g (-P) := by
    apply (nefCurveCriterion g hg.1 hx _ (by simpa using realSub realZero hP.1)).mpr
    intro R hR
    rw [degreeNeg hx R hP.1,degreeQPull hx hg.2.1 hqc hpull R hR,neg_zero]
  have ht : Ample g (M-(K+G)) := by
    rw [show M-(K+G) = P-(K+G)+M+ -P by abel]
    exact ampleAddNef _ hg.1 hx _ _
      (ampleAddNef _ hg.1 hx _ _ (ampleFactor hx hπ hg.1 he hpos) hnf) hneg
  exact bpf g hg.1 G M ⟨hk,hm,hnf,1,one_pos,by
    rw [one_smul]; exact ⟨nefOfAmple ht,_,ht,le_rfl⟩⟩

theorem steinWithBPF (hp : p.Prime) (hd : InScope p X)
    (bpf : ∀ {V : Variety k} (g : X.S ⟶ V.S), ProjectiveOver g →
      ∀ B L, Margin g K B L → SemiampleQ g L)
    (h : FaceConditions π K Δ M C) (ha : HasAmplePart π Δ)
    (hn : NefOnZero π M (K+Δ)) :
    ∃ (c : ℕ) (Y : Variety k) (f : X.S ⟶ Y.S), Stein π (K+Δ+c • M) f ∧ SemiampleQ f M := by
  exact steinWithLower hp hd bpf h (lower hp h.1 h.2.1 h.2.2.2.1 ha) hn

end BCHM.BPF.Face
end
