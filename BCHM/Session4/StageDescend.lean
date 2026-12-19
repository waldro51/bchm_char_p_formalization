module

public import BCHM.Types.BasePointFree
import BCHM.Session4.StageRestrict
import BCHM.Session4.FibreDimensions
import BCHM.Session4.ExPullback
import BCHM.Session1.Restriction
import BCHM.Session2.FoundationsLift
import BCHM.Session5.DesNef
import BCHM.Session5.MovCovers
import BCHM.Session5.MovContractions
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u

namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] {X U Y W : Variety k} {π : X.S ⟶ U.S}
  {v : Y.S ⟶ U.S} {b : W.S ⟶ Y.S} {L : Divisor X}

private theorem realOfIndex {D : Divisor X} (h : QCartier D) : RCartier D := by
  obtain ⟨m, hm, hD⟩ := h
  have h' := realSmul (realCartier hD) (m : ℝ)⁻¹
  rwa [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')] at h'

theorem qCartierOfPull (a : Modification W X) (hx : IsNormal X.S)
    (hw : IsNormal W.S) {D : Divisor X} {G : Divisor W}
    (h : QCartier D) (hp : PullsTo a D G) : QCartier G := by
  obtain ⟨m, hm, hD⟩ := h
  obtain ⟨G', hp', hG'⟩ := hD.pull hx a
  have hmp : PullsTo a (m • D) (m • G) := by
    simpa only [Nat.cast_smul_eq_nsmul ℝ] using pullsSmul a hp (m : ℝ)
  exact ⟨m, hm, samePullback a hx hw (realCartier hD) hp' hmp ▸ hG'⟩

theorem projectiveAfterModification (a : Modification W X) (hx : IsNormal X.S)
    (hcomp : ProjectiveOver (a.f ≫ π)) : ProjectiveOver π := by
  have ha := NV.contractionOfModification a hx
  have : IsIso a.f.appTop := ha.2.2.2 ⊤
  have hfield : π ≫ U.toSpec = X.toSpec := by
    apply ext_to_Spec
    change (Scheme.ΓSpecIso (.of k)).inv ≫ (π ≫ U.toSpec).appTop =
      (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop
    rw [← cancel_mono a.f.appTop, Category.assoc, Category.assoc,
      ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, ← Category.assoc,
      hcomp.2, a.projective.2]
  have : Surjective a.f := ⟨ha.2.2.1⟩
  have : IsProper (a.f ≫ π) := isProper_of_isProjectiveMorphism _ hcomp.1
  have : UniversallyClosed π := UniversallyClosed.of_comp_surjective a.f π
  have : LocallyOfFiniteType (π ≫ U.toSpec) := hfield.symm ▸ finiteTypeStructure X
  have : LocallyOfFiniteType π := locallyOfFiniteType_of_comp π U.toSpec
  have : IsSeparated (π ≫ U.toSpec) := hfield.symm ▸ X.quasiProjective.isSeparated
  have : IsSeparated π := IsSeparated.of_comp π U.toSpec
  have hproper : IsProper π := (isProper_iff π).mpr ⟨inferInstance,inferInstance,inferInstance⟩
  refine ⟨isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.mpr ⟨?_, hproper⟩, hfield⟩
  obtain ⟨n, i, hi, hqi, hiK⟩ := X.quasiProjective
  let T := Spec (CommRingCat.of k)
  let f : X.S ⟶ projectiveSpaceOver n U.S :=
    pullback.lift π (i ≫ projectiveSpaceOver.toIntegralAtUniverse n T) (Subsingleton.elim _ _)
  let g : projectiveSpaceOver n U.S ⟶ projectiveSpaceOver n T :=
    pullback.lift (pullback.fst _ _ ≫ U.toSpec) (pullback.snd _ _) (Subsingleton.elim _ _)
  have hfg : f ≫ g = i := by
    apply pullback.hom_ext
    · change i ≫ pullback.fst _ _ = X.toSpec at hiK
      simpa only [f, g, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc] using
        hfield.trans hiK.symm
    · simp only [f, g, Category.assoc, pullback.lift_snd, projectiveSpaceOver.toIntegralAtUniverse]
  have : IsImmersion (f ≫ g) := hfg.symm ▸ hi
  let r : projectiveSpaceOver n U.S ⟶ U.S := pullback.fst _ _
  have hfr : f ≫ r = π := pullback.lift_fst _ _ _
  have : IsProper r := isProper_projectiveSpaceOver n U.S
  have : IsProper (f ≫ r) := hfr.symm ▸ hproper
  exact ⟨n, f, IsImmersion.of_comp f g, QuasiCompact.of_comp f r, hfr⟩

/-- Pullback along a projective surjection reflects nefness. Lift each test
curve to a finite cover and compare degrees, including the covering degree. -/
theorem nefOfQPull [IsAlgClosed k] (hY : IsNormal Y.S) (hW : IsNormal W.S)
    (hv : ProjectiveOver v) (hb : Contraction b)
    {P : Divisor Y} {M : Divisor W} (hP : QCartier P)
    (hProj : ProjectiveOver (b ≫ v)) (hM : Nef (b ≫ v) M)
    (hPull : QPull b M P) : Nef v P := by
  have hpr := realOfIndex hP
  obtain ⟨m, G, hm, hG, f, hf⟩ := hPull
  refine (nefCurveCriterion v hv hY P hpr).mpr fun C hC => ?_
  obtain ⟨A, g, hgf, hgs, hdiag⟩ := Foundations.coverLift b hb.1 hb.2.2.1 C
  have hnonconst : ∃ x y : A.T.S, (A.f ≫ b) x ≠ (A.f ≫ b) y := by
    obtain ⟨x, y, hne⟩ := C.nonconstant
    obtain ⟨x', rfl⟩ := hgs x
    obtain ⟨y', rfl⟩ := hgs y
    exact ⟨x', y', by rwa [← hdiag]⟩
  let C' : Curve Y := ⟨A.T, A.normal, A.dim, A.proper, A.f ≫ b,
    by rw [Category.assoc, hb.1.2, A.overK], hnonconst⟩
  have hA : A.Vertical (b ≫ v) := by
    intro x y
    change v ((A.f ≫ b) x) = v ((A.f ≫ b) y)
    rw [← hdiag]
    exact hC (g x) (g y)
  have he : g ≫ C.f = C'.f := hdiag
  have := hgf
  obtain ⟨d, e, hd, he', hd'⟩ := NV.coverDegree g hgs
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hMdeg := (nefCurveCriterion (b ≫ v) hProj hW M hM.1).mp hM A hA
  have hRcM : RCartier (m • M) := by
    simpa only [Nat.cast_smul_eq_nsmul ℝ] using realSmul hM.1 (m : ℝ)
  have hprincipal := degreePrincipal hW A hf
  have hlin := linearDegree hW A (m • M) G (-1) hRcM (realCartier hG.2.1)
  rw [neg_one_smul, ← sub_eq_add_neg, hprincipal] at hlin
  have heq : degree A (m • M) = degree A G := by linarith
  have hGpos : 0 ≤ degree A G := by
    rw [← heq, ← Nat.cast_smul_eq_nsmul ℝ, degree_smul hW A hM.1]
    exact mul_nonneg hmpos.le hMdeg
  have hpull : Restricts b (m • P) G :=
    ⟨1, fun _ => 1, fun _ => m • P, fun _ => G, fun _ => hG, by simp, by simp⟩
  have hmatch : degree A G = degree C' (m • P) :=
    NV.mapDegRestriction hW hW hY A A.overK hb.1.2 hpull
  have hcover := degreeCover hY C C' g he d e he' hd' (m • P) (realCartier hG.1)
  rw [hmatch, hcover, ← Nat.cast_smul_eq_nsmul ℝ, degree_smul hY C hpr] at hGpos
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hGpos hdpos) hmpos

/-- A rationally descended weight is trivial on the generic fibre up to a power. -/
theorem genericTrivialOfQPull (hc : Contraction π) {P : Divisor U}
    (h : QPull π L P) : GenericTrivial π L := by
  obtain ⟨m, G, hm, hG, f, hf⟩ := h
  obtain ⟨_, _, t, s, ht, hs, hframes⟩ := hG
  have : Surjective π := ⟨hc.2.2.1⟩
  rw [map_genericPoint_of_isDominant π] at ht
  have ht0 : t ≠ 0 := by
    obtain ⟨_, _, h⟩ := ht
    exact h.1
  have hu : RestrictsFunction π (t / t) 1 := ⟨1, by simp [ht0], map_one _⟩
  refine ⟨m, f*s, hm, mul_ne_zero hf.1 hs, fun E hE => ?_⟩
  obtain ⟨a,b,ha,hb,hb0,he⟩ := hframes E
  have htE : LocalEquation (m • P) (π E.val) t := hE.symm ▸ ht
  have ho := order_agreement hc.2.1 E ha htE ht0 hb hu one_ne_zero
  have hp := hf.2 E
  rw [Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul, he] at hp
  simp only [ord, Scheme.ord_mul hf.1 hs, Int.cast_add]
  unfold ord at ho
  simp only [Scheme.ord_one, Pi.zero_apply] at ho
  simp only [ord, Scheme.ord_mul hs hb0, ho, add_zero] at hp
  linarith


end BCHM.BPF
end
