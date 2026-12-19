module

public import BCHM.Session4.StageSupportSaturate
import BCHM.Session4.StageFibreCurve
import BCHM.Session4.Negativity
import BCHM.Session4.ExPullback
import BCHM.Session4.ExRationalLC
import BCHM.Session5.Vertices
import BCHM.Session5.MovContractions
import BCHM.Session5.SteinBase
import BCHM.Session1.ProjectiveAmple
import BCHM.Session4.StageDescend
import BCHM.Session1.SystemsOrders

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5 Bounded
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}

/-- A relative polarization gives an effective exceptional divisor of
strictly negative degree on every vertical curve. -/
theorem exceptionalDegreeDivisor (g : Modification Y X)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hf : QFactorial X) :
    ∃ A : Divisor Y, 0 ≤ A ∧ QCartier A ∧
      (∀ Q ∈ A.support, Exceptional g Q) ∧
      (∀ C : Curve Y, C.Vertical g.f → degree C A < 0) ∧
      ∀ α, Extremal g.f α → α A < 0 := by
  obtain ⟨H,hH,_⟩ := effectiveAmple hy g.projective
  obtain ⟨J,hJ,_⟩ := pushforwardUnique g hx hy H
  have hHq : QCartier H := ⟨1,one_pos,by simpa using hH.1⟩
  have hJq : QCartier J := qcOfRat hf fun Q => by
    obtain ⟨F,hF⟩ := (g.primeOver hx Q).exists
    rw [← hJ Q F hF]
    exact ratOfQC hHq F
  obtain ⟨G,hG,hGr,_⟩ := pullbackExists hx hy g J (qCartierReal hJq)
  have hGq := qCartierOfPull g hx hy hJq hG
  have hAq : QCartier (G-H) := by
    apply rationalCartierOfReal (realSub hGr (realCartier hH.1))
    intro Q
    obtain ⟨a,ha⟩ := ratOfQC hGq Q
    obtain ⟨b,hb⟩ := ratOfQC hHq Q
    exact ⟨a-b,by rw [Finsupp.sub_apply,ha,hb,Rat.cast_sub]⟩
  have hzero (Q : Prime X) (F : Prime Y) (he : g.f F.val = Q.val) : (G-H) F = 0 := by
    rw [Finsupp.sub_apply,(hG.pushesTo hx hy) Q F he,← hJ Q F he,sub_self]
  have hdeg (C : Curve Y) (hC : C.Vertical g.f) : degree C (G-H) < 0 := by
    rw [degreeSub hy C hGr (realCartier hH.1),
      degreePullConstant g hx hy C hC (qCartierReal hJq) hG,zero_sub,neg_lt_zero]
    exact NV.amplePositiveDegree hy C (ampleOfCartier hH) hC
  have hn : Nef g.f (-(G-H)) :=
    (nefCurveCriterion g.f g.projective hy _ (by simpa only [neg_one_smul] using realSmul (qCartierReal hAq) (-1))).mpr fun C hC => by
      rw [degreeNeg hy C (qCartierReal hAq)]
      exact neg_nonneg.mpr (hdeg C hC).le
  have hpos : 0 ≤ G-H := by
    have h := nefNonpositive g hx hy hn (fun Q F he => by rw [Finsupp.neg_apply,hzero Q F he,neg_zero])
    exact neg_nonpos.mp h
  refine ⟨_,hpos,hAq,fun F hF he => Finsupp.mem_support_iff.mp hF
    (hzero ⟨_,he⟩ F rfl),hdeg,?_⟩
  intro α hα
  have hG0 := cone_eq hGr realZero (fun C hC =>
    (degreePullConstant g hx hy C hC (qCartierReal hJq) hG).trans (degreeZero hy C).symm) hα.1
  have hα0 : α 0 = 0 := by
    have h := cone_linear hy (realZero (X := Y)) realZero 1 hα.1
    simpa using h.symm
  have hHA := (ampleConeCriterion _ g.projective hy _ (realCartier hH.1)).mp
    (ampleOfCartier hH) α hα.1 hα.2.1
  rw [sub_eq_add_neg,← neg_one_smul ℝ H,cone_linear hy hGr (realCartier hH.1) (-1) hα.1,
    hG0,hα0,zero_add,neg_one_mul]
  exact neg_lt_zero.mpr hHA

/-- Outside the old saturated locus, at most one exceptional prime
remains. Its union with the old locus is saturated as well. -/
theorem thresholdFloorSaturated (g : Modification Y X)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hf : QFactorial X)
    (V : Prime Y) (Z₀ : Set X.S) (hZ₀ : IsClosed Z₀)
    (he : ∀ Q, Exceptional g Q → Q = V ∨ g.f Q.val ∈ Z₀) :
    g.f ⁻¹' (g.f '' (V.locus ∪ g.f ⁻¹' Z₀)) = V.locus ∪ g.f ⁻¹' Z₀ := by
  have : IsProper g.f := isProper_of_isProjectiveMorphism _ g.projective.1
  have := finiteTypeStructure Y
  have : JacobsonSpace Y.S := LocallyOfFiniteType.jacobsonSpace Y.toSpec
  let F := V.locus ∪ g.f ⁻¹' Z₀
  have hF : IsClosed F := isClosed_closure.union (hZ₀.preimage g.f.continuous)
  have hpre := (g.f.isClosedMap _ hF).preimage g.f.continuous
  refine Set.Subset.antisymm ?_ (fun x hx' => ⟨x,hx',rfl⟩)
  intro x hx'
  by_contra hnot
  obtain ⟨w,⟨hw,hnw⟩,hwc⟩ := nonempty_inter_closedPoints
    (show ((g.f ⁻¹' (g.f '' F)) ∩ Fᶜ).Nonempty from ⟨x,hx',hnot⟩)
    (hpre.isLocallyClosed.inter hF.isOpen_compl.isLocallyClosed)
  obtain ⟨a,ha,haw⟩ := hw
  have hnos : g.f w ∉ Z₀ := fun h => hnw (.inr h)
  have haV : a ∈ V.locus := by
    rcases ha with h|h
    · exact h
    exact (hnos (haw ▸ h)).elim
  have hwV : w ∉ V.locus := fun h => hnw (.inl h)
  have hw' : IsClosed ({g.f w} : Set X.S) := by
    rw [← Set.image_singleton]
    exact g.f.isClosedMap _ hwc
  let hc := NV.contractionOfModification g hx
  obtain ⟨C,hCv,_,hout⟩ := exists_curve_in_closed_fibre_crossing hc (g.f w) hw'
    V.locus isClosed_closure (connectedSingleton hy hc _)
    ⟨a,haw,haV⟩ ⟨w,rfl,hwV⟩
  obtain ⟨A,hA,hAq,hAE,hD,_⟩ := exceptionalDegreeDivisor g hx hy hf
  have hm (z : Y.S) (hz : z ∈ support A) : z ∈ F := by
    obtain ⟨Q,hQ,hzQ⟩ := Set.mem_iUnion₂.mp hz
    rcases he Q (hAE Q hQ) with rfl|h
    · exact .inl hzQ
    exact .inr (((specializes_iff_mem_closure.mpr hzQ).map g.f.continuous).mem_closed hZ₀ h)
  have hout' : ¬ Set.range C.f ⊆ support A := by
    intro hcov
    obtain ⟨z,⟨c,rfl⟩,hz⟩ := Set.not_subset.mp hout
    rcases hm _ (hcov ⟨c,rfl⟩) with hVz | hs
    · exact hz hVz
    exact hnos (hCv c ▸ hs)
  exact (not_lt_of_ge (degreeEffectiveOnCurve hy C hAq hA hout').1)
    (hD C (fun c d => (hCv c).trans (hCv d).symm))

end BCHM.BPF
end
