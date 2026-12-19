module

public import BCHM.Session4.Mobile
public import BCHM.Session4.ExPullback
import BCHM.Session5.Vertical
import BCHM.Session5.Principal
import BCHM.Session5.DescendTwists
import StacksFrontier.AlgebraicGeometry.SectionExtension.Ample
import StacksFrontier.AlgebraicGeometry.Blowup.BlowUpIsProjective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Effective representatives avoiding a prescribed prime. With a movable
class of the form D = pullback − F, F effective, adding large multiples
of F back to these representatives gives effective divisors in a single
relative numerical class.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.ProjectiveFromSections
open scoped Classical
universe u
namespace BCHM.Session4.FullProgram
open Session1 Session5 Stacks.Ample Stacks.SectionExtension
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

/-- Clear poles off O by a vertical twist which avoids x. -/
private theorem clearAway (hx : IsNormal X.S) (O : U.S.Opens)
    {x : X.S} (ho : π x ∈ O) :
    ∃ D, RelLinEq π D 0 ∧ 0 ≤ D ∧
      (∀ P : Prime X, π P.val ∉ O → 1 ≤ D P) ∧
      ∀ P : Prime X, P.val = x → D P = 0 := by
  obtain ⟨_, L, hL, hA⟩ :=
    Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective U.toSpec U.quasiProjective
  have ha := Stacks.HProjective.isAmple_of_isRelativelyAmple_of_isAffine U.toSpec L hA
  obtain ⟨n, hn, s, hs, hs'⟩ := isBasisNonvanishing_of_isSectionRatio U.S L
    (isSectionRatio_of_isAmple L ha) ha _ O ho
  obtain ⟨a, he⟩ := Stacks.AmpleFiniteAvoidance.exists_powSections_nvLocus_eq L n s
  obtain ⟨N, b, F, c, _, _, hb, _, hcov⟩ := exists_common_degree_affine_cover L ha hn a
  obtain ⟨t, ht⟩ := exists_tensorPow_section_nonvanishingLocus_eq L N b
  choose z hz using fun i => exists_tensorPow_section_nonvanishingLocus_eq L N (c i)
  let M := tensorPowModule U.S L (N : ℤ)
  let w : Option F → Γ(M, ⊤) := fun i => Option.elim i t z
  have hc (x : U.S) : ∃ i, x ∈ nvCover w i := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov (show x ∈ (⊤ : U.S.Opens) from trivial))
    refine ⟨some i, ?_⟩
    have hi' : x ∈ Stacks.AmpleFiniteAvoidance.nvLocus L (c i) := hi
    rw [← hz i] at hi'
    exact hi'
  have ht' : nvCover w none =
      Stacks.NonvanishingOpen.nonvanishingOpen U.S (tensorPowModule U.S L (n : ℤ)) s := by
    apply Opens.ext
    exact ht.trans (hb.trans he)
  have hη : π (genericPoint X.S) ∈ nvCover w none :=
    ((genericPoint_specializes x).map π.continuous).mem_open (nvCover w none).isOpen
      (by rw [ht']; exact hs)
  obtain ⟨D,hd,_,_,h⟩ := chartTwistData w hx hc none hη
  obtain ⟨g,hg,hz,hpos⟩ := h none hη
  obtain ⟨I,hI,_⟩ := principalExists g hg
  have he (P : Prime X) : (D+I) P = (ord P g : ℝ) + D P := by
    rw [Finsupp.add_apply,hI.2,add_comm]
  refine ⟨D+I,?_,fun P => ?_,fun P hp => ?_,fun P hp => ?_⟩
  · simpa using (RelLinEq.ofTwist hd).add (RelLinEq.ofTwist (principalTwist hI π))
  · rw [Finsupp.zero_apply,he]
    by_cases hP : π P.val ∈ nvCover w none
    · exact (hz P hP).ge
    exact zero_le_one.trans (hpos P hP)
  · rw [he]
    exact hpos P (fun h => hp (hs' (by rwa [ht'] at h)))
  · rw [he]
    exact hz P (by rw [hp,ht']; exact hs)

theorem mobileMember (hx : IsNormal X.S) {D : Divisor X} (hm : IsMobile π D)
    (E : Prime X) : ∃ G, 0 ≤ G ∧ RelLinEq π G D ∧ G E = 0 := by
  obtain ⟨_,m,hm,_,h⟩ := hm
  obtain ⟨V,hV,f,hf,hf0,O,hO,heq⟩ := h E
  obtain ⟨T,hTlin,hTeff,hTpos,hTz⟩ := clearAway hx V.val (x := E.val) (π := π) hV
  obtain ⟨L, hL, _⟩ := principalExists f hf0
  let F := D + (m : ℝ)⁻¹ • L
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hs (P : Prime X) (hp : π P.val ∈ V.val) : 0 ≤ F P := by
    have he := (unroundedSectionTest _ _ _ _ hf0).mp hf P hp
    change 0 ≤ (D + (m : ℝ)⁻¹ • L) P
    rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hL.2,
      ← mul_nonneg_iff_of_pos_left hm', mul_add, mul_inv_cancel_left₀ hm'.ne', add_comm]
    exact he
  obtain ⟨a, ha⟩ := (F.support.finite_toSet.image (fun P => - F P)).bddAbove
  let t := max a 0
  have ht : 0 ≤ t := le_max_right _ _
  have hprincipal := Session5.principalTwist hL π
  refine ⟨F + t • T, ?_, ?_, ?_⟩
  · intro P
    rw [Finsupp.zero_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hP : P ∈ F.support
    · by_cases hPV : π P.val ∈ V.val
      · exact add_nonneg (hs P hPV) (mul_nonneg ht (hTeff P))
      rw [add_comm]
      exact neg_le_iff_add_nonneg.mp
        ((ha (Set.mem_image_of_mem _ hP)).trans
          ((le_max_left a 0).trans (le_mul_of_one_le_right ht (hTpos P hPV))))
    rw [Finsupp.notMem_support_iff.mp hP, zero_add]
    exact mul_nonneg ht (hTeff P)
  · simpa only [F, add_zero, smul_zero] using
      ((RelLinEq.refl π D).add ((RelLinEq.ofTwist hprincipal).smul (m : ℝ)⁻¹)).add
        (hTlin.smul t)
  · rw [Finsupp.add_apply,Finsupp.smul_apply,hTz E rfl,smul_zero,add_zero]
    change (D + (m : ℝ)⁻¹ • L) E = 0
    rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hL.2,←mul_right_inj' hm'.ne',
      mul_add,mul_inv_cancel_left₀ hm'.ne',mul_zero,add_comm]
    exact heq E hO

variable [IsAlgClosed k]

theorem movableMember (hp : ProjectiveOver π) (hx : IsNormal X.S) (hf : QFactorial X)
    {D : Divisor X} (hm : Movable π D) (E : Prime X) {A : Divisor X} (ha : Ample π A) :
    ∃ G, 0 ≤ G ∧ NumEq π G (D+A) ∧ G E = 0 := by
  obtain ⟨n,c,H,hH,hn⟩ := hm.2 _ ha
  choose G hG hlin hz using fun i => mobileMember hx (hH i).2 E
  refine ⟨∑ i, c i • G i,Finset.sum_nonneg fun i _ => smul_nonneg (hH i).1 (hG i),?_,?_⟩
  · have hl := RelLinEq.sum Finset.univ (fun i => (hlin i).smul (c i))
    obtain ⟨b⟩ := numericalLattice π hp hx
    have he (M N : Divisor X) := b.detects M N (realCartierOfFactorial hf _) (realCartierOfFactorial hf _)
    exact (he _ _).mpr (((he _ _).mp (numericalOfLinear π hp hx _ _ hl)).trans ((he _ _).mp hn).symm)
  · simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,hz,smul_zero,Finset.sum_const_zero]

theorem effectiveInFixedClass (hp : ProjectiveOver π) (hx : IsNormal X.S) (hf : QFactorial X)
    {D F : Divisor X} (hm : Movable π D) (hn : NumEq π (D+F) 0)
    {E : Prime X} (hz : F E = 0) {A : Divisor X} (ha : Ample π A)
    (r : ℝ) (hr : 0 < r) :
    ∃ G, r • F ≤ G ∧ NumEq π G A ∧ G E = 0 := by
  obtain ⟨J,hJ,he,hz'⟩ := movableMember hp hx hf hm E (ampleScale ha (inv_pos.mpr hr))
  refine ⟨r • (J+F),smul_le_smul_of_nonneg_left (le_add_of_nonneg_left hJ) hr.le,
    ?_,by simp [hz,hz']⟩
  obtain ⟨b⟩ := numericalLattice π hp hx
  have eq (M N : Divisor X) := b.detects M N (realCartierOfFactorial hf _) (realCartierOfFactorial hf _)
  have he' := (eq _ _).mp he
  have hn' := (eq _ _).mp hn
  rw [map_add,map_zero] at hn'
  rw [eq,map_smul,map_add,he',map_add,add_right_comm,hn',zero_add,map_smul,smul_inv_smul₀ hr.ne']

end BCHM.Session4.FullProgram
end
